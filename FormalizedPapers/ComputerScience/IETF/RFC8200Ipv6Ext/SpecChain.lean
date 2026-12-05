/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The specification walk over the octets that carry a chain.

`walk_chainEncodes` says the RFC 8200 §4 walk over any octet string that
carries a well-formed chain (`ChainEncodes`, whatever the octets the walk does
not read hold) yields the chain-level outcome, so a statement about chains is
a statement about every packet that carries one.  `walk_encodeChain` is its
instance for the canonical zero-filled encoding `encodeChain`.
-/
import FormalizedPapers.ComputerScience.IETF.RFC8200Ipv6Ext.Chain

namespace Ipv6Ext
namespace Spec

set_option maxRecDepth 8000

/-- RFC 8200 §4 at the end of the chain: the first Next Header value that is
not an extension header selects the upper-layer header. -/
def terminal (nh : UInt8) (off : Nat) : Outcome :=
  match classify nh with
  | .upper => .l4 nh off
  | .noNext => .noL4 .noNextHeader
  | .esp => .noL4 .stoppedAtEsp
  | _ => .truncated

/-- A Next Header value that ends the chain: not an extension header to walk
past.  (ESP is an extension header, but the walk cannot step past it without its Security
Association.) -/
def isTerminalValue (nh : UInt8) : Bool :=
  match classify nh with
  | .upper | .noNext | .esp => true
  | _ => false

/-- What RFC 8200 §4 yields for the chain `hs` followed by `final`, the chain
starting at offset `off`.  As in the walk, a header whose length octet its own
RFC rules out (`ahWellFormed`, `uniformLenOk`) yields `malformed` at its offset,
and a Fragment header with a non-zero offset yields `nonFirstFragment`.  The
kinds are taken as given: `Hdr.wf` is what requires a uniform-format header's
kind to be a uniform-format value. -/
def chainOutcome : List Hdr → UInt8 → Nat → Outcome
  | [], final, off => terminal final off
  | h :: hs, final, off =>
    match h with
    | .frag o _ =>
      if o ≠ 0 then .noL4 .nonFirstFragment else chainOutcome hs final (off + h.size)
    | .ah l =>
      if ahWellFormed l then chainOutcome hs final (off + h.size) else .malformed AH off
    | .uniform k l =>
      if uniformLenOk k l then chainOutcome hs final (off + h.size) else .malformed k off

/-! ### Stepping over one header -/

theorem walkAux_uniform {k l n : UInt8} (hk : classify k = .uniform)
    (hok : uniformLenOk k l = true) {b : Buf} (hb : (Hdr.uniform k l).Encodes n b)
    (rest : Buf) (off fuel : Nat) :
    walkAux (b ++ rest) off k (fuel + 1) = walkAux rest (off + uniformLen l) n fuel := by
  have hlen := Hdr.encodes_length hb
  obtain ⟨body, rfl, -⟩ := hb
  have hd : dropExact (uniformLen l) (n :: l :: (body ++ rest)) = some rest := by
    have := dropExact_append (n :: l :: body) rest
    rwa [hlen] at this
  show walkAux (n :: l :: (body ++ rest)) off k (fuel + 1) = _
  rw [walkAux, hk]
  simp only [read2_cons, hok, ite_true, hd]

theorem walkAux_ah {l n : UInt8} (hok : ahWellFormed l = true) {b : Buf}
    (hb : (Hdr.ah l).Encodes n b) (rest : Buf) (off fuel : Nat) :
    walkAux (b ++ rest) off AH (fuel + 1) = walkAux rest (off + ahLen l) n fuel := by
  have hlen := Hdr.encodes_length hb
  obtain ⟨body, rfl, -⟩ := hb
  have hd : dropExact (ahLen l) (n :: l :: (body ++ rest)) = some rest := by
    have := dropExact_append (n :: l :: body) rest
    rwa [hlen] at this
  show walkAux (n :: l :: (body ++ rest)) off AH (fuel + 1) = _
  rw [walkAux, show classify AH = Class.ah from rfl]
  simp only [read2_cons, hok, ite_true, hd]

theorem walkAux_frag {o : Nat} {m : Bool} {n : UInt8} {b : Buf}
    (hb : (Hdr.frag o m).Encodes n b) (rest : Buf) (off fuel : Nat) :
    walkAux (b ++ rest) off FRAGMENT (fuel + 1)
      = if o ≠ 0 then .noL4 .nonFirstFragment
        else walkAux rest (off + fragLen) n fuel := by
  have hlen := Hdr.encodes_length hb
  obtain ⟨r, o1, o2, ident, rfl, -, hoff, -⟩ := hb
  have hd : dropExact fragLen (n :: r :: o1 :: o2 :: (ident ++ rest)) = some rest := by
    have := dropExact_append (n :: r :: o1 :: o2 :: ident) rest
    rwa [hlen] at this
  show walkAux (n :: r :: o1 :: o2 :: (ident ++ rest)) off FRAGMENT (fuel + 1) = _
  rw [walkAux, show classify FRAGMENT = Class.fragment from rfl]
  simp only [read4_cons, hd, hoff]
  by_cases h : o = 0 <;> simp [h]

/-! ### The walk over a whole chain -/

/-- RFC 8200 §4 over the octets of any well-formed chain: for every chain `hs`
of well-formed headers, followed by a value that ends the chain or containing a
Fragment header with a non-zero offset, and every octet string that carries it
(`ChainEncodes`: the octets the walk does not read may hold anything), the walk
over that string followed by any payload yields the chain-level outcome, given
fuel at least the number of headers. -/
theorem walk_chainEncodes (hs : List Hdr) (final : UInt8) (chain payload : Buf)
    (henc : ChainEncodes hs final chain) (hwf : ∀ h ∈ hs, h.wf = true)
    (hfin : isTerminalValue final = true ∨ firstNonFirstFragment hs = true)
    (off fuel : Nat) (hfuel : hs.length ≤ fuel) :
    walkAux (chain ++ payload) off (nextOf hs final) fuel = chainOutcome hs final off := by
  induction hs generalizing chain off fuel with
  | nil =>
    have hfin' : isTerminalValue final = true := by
      simpa [firstNonFirstFragment] using hfin
    simp only [ChainEncodes] at henc
    subst henc
    simp only [List.nil_append, nextOf, chainOutcome, terminal]
    simp only [isTerminalValue] at hfin'
    match fuel with
    | 0 =>
      rw [walkAux]
      cases hc : classify final <;> rw [hc] at hfin' <;> simp at hfin' <;> simp [hc]
    | f + 1 =>
      rw [walkAux]
      cases hc : classify final <;> rw [hc] at hfin' <;> simp at hfin' <;> simp [hc]
  | cons h t ih =>
    obtain ⟨hb, rest, rfl, hh, ht⟩ := henc
    match fuel with
    | 0 => simp at hfuel
    | f + 1 =>
      have hwft : ∀ x ∈ t, x.wf = true := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
      have hft : t.length ≤ f := by simp at hfuel; omega
      rw [List.append_assoc]
      cases h with
      | uniform k l =>
        have hk : classify k = .uniform ∧ uniformLenOk k l = true := by
          simpa [Hdr.wf] using hwf (.uniform k l) (by simp)
        have hfin' : isTerminalValue final = true ∨ firstNonFirstFragment t = true := by
          simpa [firstNonFirstFragment] using hfin
        rw [show nextOf (Hdr.uniform k l :: t) final = k from rfl]
        rw [walkAux_uniform hk.1 hk.2 hh, ih rest ht hwft hfin' _ _ hft]
        simp [chainOutcome, Hdr.size, hk.2]
      | ah l =>
        have hok : ahWellFormed l = true := by
          simpa [Hdr.wf] using hwf (.ah l) (by simp)
        have hfin' : isTerminalValue final = true ∨ firstNonFirstFragment t = true := by
          simpa [firstNonFirstFragment] using hfin
        rw [show nextOf (Hdr.ah l :: t) final = AH from rfl]
        rw [walkAux_ah hok hh, ih rest ht hwft hfin' _ _ hft]
        simp [chainOutcome, Hdr.size, hok]
      | frag o m =>
        rw [show nextOf (Hdr.frag o m :: t) final = FRAGMENT from rfl]
        rw [walkAux_frag hh]
        by_cases hz : o = 0
        · subst hz
          have hfin' : isTerminalValue final = true ∨ firstNonFirstFragment t = true := by
            simpa [firstNonFirstFragment] using hfin
          simp only [ne_eq, not_true_eq_false, ite_false]
          rw [ih rest ht hwft hfin' _ _ hft]
          simp [chainOutcome, Hdr.size, fragLen]
        · simp only [ne_eq, hz, not_false_eq_true, ite_true]
          simp [chainOutcome, hz]

/-- The RFC walk over any packet that carries a well-formed chain: whatever the
`pre.length` octets in front of the chain hold (the IPv6 header, say) and
whatever the octets the walk does not read hold, the walk with the packet's own
length as fuel yields the chain-level outcome; it needs no fuel hypothesis. -/
theorem walk_chainEncodes_rfc (hs : List Hdr) (final : UInt8) (pre chain payload : Buf)
    (henc : ChainEncodes hs final chain) (hwf : ∀ h ∈ hs, h.wf = true)
    (hfin : isTerminalValue final = true ∨ firstNonFirstFragment hs = true) :
    walkRfc (pre ++ (chain ++ payload)) pre.length (nextOf hs final)
      = chainOutcome hs final pre.length := by
  have hdrop : (pre ++ (chain ++ payload)).drop pre.length = chain ++ payload :=
    List.drop_left
  simp only [walkRfc, walk, hdrop]
  refine walk_chainEncodes hs final chain payload henc hwf hfin _ _ ?_
  have := length_le_chainSize hs
  have := chainEncodes_length henc
  simp only [List.length_append]
  omega

/-- `walk_chainEncodes` for the canonical zero-filled encoding `encodeChain`. -/
theorem walk_encodeChain (hs : List Hdr) (final : UInt8) (payload : Buf)
    (hwf : ∀ h ∈ hs, h.wf = true) (hfin : isTerminalValue final = true)
    (off fuel : Nat) (hfuel : hs.length ≤ fuel) :
    walkAux (encodeChain hs final ++ payload) off (nextOf hs final) fuel
      = chainOutcome hs final off :=
  walk_chainEncodes hs final _ payload (encodeChain_encodes hs final hwf) hwf (.inl hfin)
    off fuel hfuel

/-- The RFC walk, with the packet's own length as fuel, agrees with the chain
it was built from: `walk_chainEncodes_rfc` for the canonical zero-filled
encoding behind `base` zero octets. -/
theorem walk_encodeChain_rfc (hs : List Hdr) (final : UInt8) (payload : Buf)
    (hwf : ∀ h ∈ hs, h.wf = true) (hfin : isTerminalValue final = true) (base : Nat) :
    walk (List.replicate base (0 : UInt8) ++ (encodeChain hs final ++ payload)) base
        (nextOf hs final)
        ((List.replicate base (0 : UInt8) ++ (encodeChain hs final ++ payload)).length + 1)
      = chainOutcome hs final base := by
  have := walk_chainEncodes_rfc hs final (List.replicate base 0) (encodeChain hs final)
    payload (encodeChain_encodes hs final hwf) hwf (.inl hfin)
  simpa only [walkRfc, List.length_replicate] using this

/-- A chain of well-formed headers with no non-first fragment, followed by an
upper-layer value, locates that upper-layer header at the offset just past the
chain. -/
theorem chainOutcome_noFrag (hs : List Hdr) (final : UInt8) (off : Nat)
    (hwf : ∀ h ∈ hs, h.wf = true)
    (hfrag : firstNonFirstFragment hs = false) (hfin : classify final = .upper) :
    chainOutcome hs final off = .l4 final (off + chainSize hs) := by
  induction hs generalizing off with
  | nil => simp [chainOutcome, terminal, hfin, chainSize]
  | cons x t ih =>
    have hwft : ∀ y ∈ t, y.wf = true := fun y hy => hwf y (List.mem_cons_of_mem _ hy)
    have hx : x.wf = true := hwf x (by simp)
    cases x with
    | uniform k l =>
      have hok : uniformLenOk k l = true := by simp_all [Hdr.wf]
      have h' : firstNonFirstFragment t = false := by
        simpa [firstNonFirstFragment] using hfrag
      have := ih (off + (Hdr.uniform k l).size) hwft h'
      simp only [chainOutcome, hok, ite_true, this, chainSize, Nat.add_assoc]
    | ah l =>
      have hok : ahWellFormed l = true := by simpa [Hdr.wf] using hx
      have h' : firstNonFirstFragment t = false := by
        simpa [firstNonFirstFragment] using hfrag
      have := ih (off + (Hdr.ah l).size) hwft h'
      simp only [chainOutcome, hok, ite_true, this, chainSize, Nat.add_assoc]
    | frag o m =>
      have hz : o = 0 := by
        by_cases h : o = 0
        · exact h
        · simp [firstNonFirstFragment, h] at hfrag
      subst hz
      have h' : firstNonFirstFragment t = false := by
        simpa [firstNonFirstFragment] using hfrag
      have := ih (off + (Hdr.frag 0 m).size) hwft h'
      simp only [chainOutcome, ne_eq, not_true_eq_false, ite_false, this, chainSize,
        Nat.add_assoc]

/-- RFC 8200 §4.5 with RFC 7112 §5: a chain of well-formed headers containing a
Fragment header whose offset is non-zero never locates an upper-layer header. -/
theorem chainOutcome_nonFirstFragment (hs : List Hdr) (final : UInt8) (off : Nat)
    (hwf : ∀ h ∈ hs, h.wf = true) (h : firstNonFirstFragment hs = true) :
    ∃ r, chainOutcome hs final off = .noL4 r := by
  induction hs generalizing off with
  | nil => simp [firstNonFirstFragment] at h
  | cons x t ih =>
    have hwft : ∀ y ∈ t, y.wf = true := fun y hy => hwf y (List.mem_cons_of_mem _ hy)
    have hx : x.wf = true := hwf x (by simp)
    cases x with
    | uniform k l =>
      have hok : uniformLenOk k l = true := by simp_all [Hdr.wf]
      have h' : firstNonFirstFragment t = true := by
        simpa [firstNonFirstFragment] using h
      simpa [chainOutcome, hok] using ih (off + (Hdr.uniform k l).size) hwft h'
    | ah l =>
      have hok : ahWellFormed l = true := by simpa [Hdr.wf] using hx
      have h' : firstNonFirstFragment t = true := by
        simpa [firstNonFirstFragment] using h
      simpa [chainOutcome, hok] using ih (off + (Hdr.ah l).size) hwft h'
    | frag o m =>
      by_cases hz : o = 0
      · subst hz
        simp only [firstNonFirstFragment, ne_eq, not_true_eq_false, decide_false,
          Bool.false_or] at h
        simpa [chainOutcome] using ih (off + (Hdr.frag 0 m).size) hwft h
      · exact ⟨.nonFirstFragment, by simp [chainOutcome, hz]⟩

/-- The chain-level outcome agrees with the walk on a malformed header: an
Authentication Header with Payload Length 0 is malformed at its offset in
both. -/
example : chainOutcome [.ah 0] TCP 0 = .malformed AH 0 ∧
    walkRfc [TCP, 0, 0, 0, 0, 0, 0, 0] 0 AH = .malformed AH 0 := by decide

end Spec
end Ipv6Ext
