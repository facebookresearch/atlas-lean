/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Internet

/-!
# Transport checksums: pseudo-headers, UDP, ICMP and ICMPv6 echo

RFC 768 (UDP over IPv4), RFC 8200 §8.1 (upper-layer checksums over IPv6), RFC 792 (ICMP)
and RFC 4443 §2.3, §4.1-4.2 (ICMPv6). A message is given as 16-bit words in network
order; the checksum field is not part of the word list (it is zero while the checksum is
computed, so it adds nothing).
-/

namespace RfcCsum.Spec

/-- The two 16-bit words of a 32-bit quantity, high-order first. -/
def words32 (x : Nat) : List Nat := [x / 65536 % 65536, x % 65536]

/-- A 128-bit IPv6 address as its eight 16-bit words, high-order first. -/
abbrev Ipv6Addr := Vector UInt16 8

/-- The words of an IPv6 address. -/
def addrWords (a : Ipv6Addr) : List Nat := a.toList.map UInt16.toNat

/-- RFC 768 and RFC 9293 §3.1: the IPv4 pseudo-header of the 32-bit source and destination
addresses, a zero octet, the 8-bit protocol and the 16-bit transport length. The zero
octet and the protocol form one word. -/
def ipv4Pseudo (src dst : UInt32) (proto : UInt8) (len : UInt16) : List Nat :=
  words32 src.toNat ++ words32 dst.toNat ++ [proto.toNat, len.toNat]

/-- RFC 8200 §8.1: the IPv6 pseudo-header of the source and destination addresses, the
32-bit upper-layer packet length, three zero octets and the 8-bit next header value. -/
def ipv6Pseudo (src dst : Ipv6Addr) (len : UInt32) (nh : UInt8) : List Nat :=
  addrWords src ++ addrWords dst ++ words32 len.toNat ++ [0, nh.toNat]

/-- RFC 768: "If the computed checksum is zero, it is transmitted as all ones." -/
def udpField (computed : Nat) : Nat := if computed = 0 then 65535 else computed

/-- RFC 768 over IPv4: an all-zero field means the sender generated no checksum, which a
receiver accepts unchecked; otherwise the field must verify. -/
def udpAcceptV4 (covered : List Nat) (field : Nat) : Bool :=
  field == 0 || verifies (field :: covered)

/-- RFC 8200 §8.1 over IPv6: "IPv6 receivers must discard UDP packets containing a zero
checksum"; otherwise the field must verify. -/
def udpAcceptV6 (covered : List Nat) (field : Nat) : Bool :=
  field != 0 && verifies (field :: covered)

/-- RFC 792 Echo: type 8 in the high octet of the first word, the code in the low octet.
RFC 792 and RFC 4443 fix Code 0 for echo messages. The code is a parameter because Katran
rewrites whatever code arrives; every theorem quantifies over all codes below 256, Code 0
among them. -/
def echoRequestWord (code : Nat) : Nat := 8 * 256 + code

/-- RFC 792 Echo Reply: type 0. -/
def echoReplyWord (code : Nat) : Nat := code

/-- RFC 4443 §4.1: Echo Request is type 128. -/
def echo6RequestWord (code : Nat) : Nat := 128 * 256 + code

/-- RFC 4443 §4.2: Echo Reply is type 129. -/
def echo6ReplyWord (code : Nat) : Nat := 129 * 256 + code

/-- RFC 792: "To form an echo reply message, the source and destination addresses are
simply reversed, the type code changed to 0, and the checksum recomputed." `rest` holds
the identifier, the sequence number and the data. The ICMP checksum covers only the
message. -/
def echoReplyChecksum (code : Nat) (rest : List Nat) : Nat :=
  checksum (echoReplyWord code :: rest)

/-- RFC 4443 §2.3: the ICMPv6 checksum also covers the IPv6 pseudo-header, with next
header 58. `src` and `dst` are the reply's addresses and `len` its ICMPv6 length. -/
def echo6ReplyChecksum (src dst : Ipv6Addr) (len : UInt32) (code : Nat) (rest : List Nat) :
    Nat :=
  checksum (ipv6Pseudo src dst len 58 ++ echo6ReplyWord code :: rest)

theorem words32_words16 (x : Nat) : Words16 (words32 x) := by
  intro w hw
  simp only [words32, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> omega

/-- Swapping source and destination leaves the IPv4 pseudo-header sum unchanged, so a
reply that swaps addresses keeps the transport checksum. -/
theorem ipv4Pseudo_swap_sum (src dst : UInt32) (proto : UInt8) (len : UInt16) :
    (ipv4Pseudo dst src proto len).sum = (ipv4Pseudo src dst proto len).sum := by
  simp only [ipv4Pseudo, words32, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- The same for the IPv6 pseudo-header (RFC 4443 §2.3 with RFC 8200 §8.1). -/
theorem ipv6Pseudo_swap_sum (src dst : Ipv6Addr) (len : UInt32) (nh : UInt8) :
    (ipv6Pseudo dst src len nh).sum = (ipv6Pseudo src dst len nh).sum := by
  simp only [ipv6Pseudo, List.sum_append]
  omega

theorem addrWords_words16 (a : Ipv6Addr) : Words16 (addrWords a) := by
  intro w hw
  simp only [addrWords, List.mem_map] at hw
  obtain ⟨x, _, rfl⟩ := hw
  exact x.toNat_lt

theorem ipv4Pseudo_words16 (src dst : UInt32) (proto : UInt8) (len : UInt16) :
    Words16 (ipv4Pseudo src dst proto len) := by
  intro w hw
  have := proto.toNat_lt; have := len.toNat_lt
  simp only [ipv4Pseudo, words32, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  omega

theorem ipv6Pseudo_words16 (src dst : Ipv6Addr) (len : UInt32) (nh : UInt8) :
    Words16 (ipv6Pseudo src dst len nh) := by
  intro w hw
  have := nh.toNat_lt
  simp only [ipv6Pseudo, words32, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with ((hw | hw) | hw | hw) | hw | hw
  · exact addrWords_words16 src w hw
  · exact addrWords_words16 dst w hw
  · omega
  · omega
  · omega
  · omega

/-- RFC 768: the transmitted field is never zero, so it is never read as "no checksum". -/
theorem udpField_ne_zero (c : Nat) : udpField c ≠ 0 := by
  unfold udpField; split <;> omega

/-- RFC 768: a computed checksum mapped by `udpField` verifies, over IPv4 and IPv6. -/
theorem udpField_accepted (ws : List Nat) (h : Words16 ws) :
    udpAcceptV4 ws (udpField (checksum ws)) = true ∧
      udpAcceptV6 ws (udpField (checksum ws)) = true := by
  have hv := verifies_checksum ws h
  have hlt := checksum_lt ws
  have key : verifies (udpField (checksum ws) :: ws) = true := by
    unfold udpField
    split
    · rename_i h0
      rw [verifies_field_iff ws h _ hlt, h0] at hv
      rw [verifies_field_iff ws h 65535 (by omega)]
      exact ⟨by omega, by omega⟩
    · exact hv
  simp [udpAcceptV4, udpAcceptV6, key, udpField_ne_zero]

/-- RFC 8200 §8.1: a computed checksum of zero placed unmapped (as 0) is discarded by an
IPv6 receiver although it is arithmetically valid. -/
theorem udp_zero_field_v6_rejected (ws : List Nat) : udpAcceptV6 ws 0 = false := by
  simp [udpAcceptV6]

/-- RFC 792 reply checksum verifies (RFC 1071 receiver check). -/
theorem echoReply_verifies (code : Nat) (hc : code < 256) (rest : List Nat)
    (h : Words16 rest) :
    verifies (echoReplyChecksum code rest :: echoReplyWord code :: rest) = true := by
  apply verifies_checksum
  intro w hw
  simp only [List.mem_cons] at hw
  rcases hw with hw | hw
  · rw [hw]; unfold echoReplyWord; omega
  · exact h w hw

end RfcCsum.Spec
