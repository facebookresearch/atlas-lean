/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Name

/-!
# Host names and domain names as text (RFC 1123 §2.1, RFC 2181 §11, RFC 2782)

RFC 952, as relaxed by RFC 1123 §2.1, limits host names to letters, digits and hyphens, with a
letter or digit at each end of a label. RFC 2181 §11 allows any octets in DNS labels and limits
only lengths. RFC 2782 owner names start with the labels `_Service._Proto`. Text here is the
dotted form without escapes and without a trailing dot.
-/

namespace DnsWire

/-- Text split at each `.` (0x2E). -/
def splitDots : Bytes → List Bytes
  | [] => [[]]
  | c :: s =>
    if c.toNat = 46 then [] :: splitDots s
    else match splitDots s with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls

theorem splitDots_ne_nil (s : Bytes) : splitDots s ≠ [] := by
  cases s with
  | nil => simp [splitDots]
  | cons c s =>
    unfold splitDots
    split
    · simp
    · split <;> simp

/-- `splitDots` scanning left to right: `cur` holds the current label reversed and `acc` the
finished labels reversed; one tail call per octet. -/
def splitDotsTR : Bytes → Bytes → List Bytes → List Bytes
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: s, cur, acc =>
    if c.toNat = 46 then splitDotsTR s [] (cur.reverse :: acc) else splitDotsTR s (c :: cur) acc

theorem splitDotsTR_eq : ∀ (s cur : Bytes) (acc : List Bytes),
    splitDotsTR s cur acc =
      acc.reverse ++ (match splitDots s with | [] => [] | l :: ls => (cur.reverse ++ l) :: ls)
  | [], cur, acc => by simp [splitDotsTR, splitDots]
  | c :: s, cur, acc => by
    unfold splitDotsTR splitDots
    split
    · rw [splitDotsTR_eq s]
      cases h : splitDots s with
      | nil => exact absurd h (splitDots_ne_nil s)
      | cons l ls => simp
    · rw [splitDotsTR_eq s]
      cases h : splitDots s with
      | nil => exact absurd h (splitDots_ne_nil s)
      | cons l ls => simp

/-- The executable form of `splitDots` (`splitDots_eq_splitDotsImpl`). -/
def splitDotsImpl (s : Bytes) : List Bytes := splitDotsTR s [] []

@[csimp] theorem splitDots_eq_splitDotsImpl : @splitDots = @splitDotsImpl := by
  funext s
  rw [splitDotsImpl, splitDotsTR_eq]
  cases h : splitDots s with
  | nil => exact absurd h (splitDots_ne_nil s)
  | cons l ls => simp

/-- The labels of dotted text with their length octets take one octet more than the text, so the
wire form of a name written in `n` characters takes `n + 2` octets. -/
theorem labelsLen_splitDots (s : Bytes) : labelsLen (splitDots s) = s.length + 1 := by
  induction s with
  | nil => simp [splitDots, labelsLen]
  | cons c s ih =>
    unfold splitDots
    split
    · simp [labelsLen_cons, ih]; omega
    · cases hs : splitDots s with
      | nil => exact absurd hs (splitDots_ne_nil s)
      | cons l ls =>
        rw [hs, labelsLen_cons] at ih
        simp [labelsLen_cons]; omega

/-- RFC 952 as amended by RFC 1123 §2.1: a host name label starts and ends with a letter or a
digit and holds only letters, digits and hyphens; RFC 1035 §2.3.4 limits it to 63 octets. -/
def HostLabel (l : Bytes) : Prop :=
  LabelOk l ∧ (∀ c ∈ l, isLDH c = true) ∧ l.head?.map isLetDig = some true ∧
    l.getLast?.map isLetDig = some true

instance instDecidableHostLabel (l : Bytes) : Decidable (HostLabel l) := inferInstanceAs (Decidable (_ ∧ _))

/-- A host name in text form: host labels separated by dots, 253 characters or less, which is the
255-octet limit of RFC 1035 §2.3.4 (`Hostname.nameOk`). -/
def Hostname (s : Bytes) : Prop := (∀ l ∈ splitDots s, HostLabel l) ∧ s.length ≤ 253

instance instDecidableHostname (s : Bytes) : Decidable (Hostname s) := inferInstanceAs (Decidable (_ ∧ _))

theorem Hostname.nameOk {s : Bytes} (h : Hostname s) : NameOk (splitDots s) :=
  ⟨fun l hl => (h.1 l hl).1, by unfold wireLen; rw [labelsLen_splitDots]; have := h.2; omega⟩

/-- A dotted-decimal component: one to three digits whose value is at most 255 (leading zeros are
allowed, as in `010`). -/
def decOctet (l : Bytes) : Bool :=
  decide (0 < l.length ∧ l.length ≤ 3) && l.all isDigit &&
    decide (l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0 ≤ 255)

/-- The dotted-decimal form `#.#.#.#` of an IPv4 address: four components, each a decimal number
0-255 (`decOctet`). -/
def DottedDecimal (s : Bytes) : Prop :=
  (splitDots s).length = 4 ∧ ∀ l ∈ splitDots s, decOctet l = true

instance instDecidableDottedDecimal (s : Bytes) : Decidable (DottedDecimal s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- RFC 1123 §2.1: "at least the highest-level component label will be alphabetic", read as: the
last label contains a letter (top labels such as `xn--p1ai` also hold digits and hyphens). -/
def TopAlpha (s : Bytes) : Prop := (splitDots s).getLast?.map (fun l => l.any isLetter) = some true

instance instDecidableTopAlpha (s : Bytes) : Decidable (TopAlpha s) :=
  inferInstanceAs (Decidable (_ = _))

/-- RFC 1123 §2.1: host name syntax with an alphabetic top label. Such a name never has the
dotted-decimal form #.#.#.# (`HostName1123.not_dottedDecimal`). -/
def HostName1123 (s : Bytes) : Prop := Hostname s ∧ TopAlpha s

theorem digit_not_letter (c : UInt8) (h : isDigit c = true) : isLetter c = false := by
  unfold isDigit at h
  unfold isLetter isUpper
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have h3 : ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 90) := fun ⟨a, _⟩ => absurd a (by omega)
  have h4 : ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 122) := fun ⟨a, _⟩ => absurd a (by omega)
  rw [decide_eq_false h3, decide_eq_false h4]
  rfl

theorem decOctet_all_digit {l : Bytes} (h : decOctet l = true) : l.all isDigit = true := by
  unfold decOctet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.2

/-- RFC 1123 §2.1: "a valid host name can never have the dotted-decimal form #.#.#.#". -/
theorem HostName1123.not_dottedDecimal {s : Bytes} (h : HostName1123 s) : ¬ DottedDecimal s := by
  intro hd
  obtain ⟨_, ht⟩ := h
  unfold TopAlpha at ht
  cases hl : (splitDots s).getLast? with
  | none => rw [hl] at ht; cases ht
  | some l =>
    rw [hl, Option.map_some] at ht
    have hany : l.any isLetter = true := Option.some.inj ht
    have hdig := decOctet_all_digit (hd.2 l (List.mem_of_getLast? hl))
    obtain ⟨c, hc, hcl⟩ := List.any_eq_true.mp hany
    rw [digit_not_letter c (List.all_eq_true.mp hdig c hc)] at hcl
    cases hcl

instance instDecidableHostName1123 (s : Bytes) : Decidable (HostName1123 s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- RFC 2181 §11: any octets, labels of 1-63 octets, 255 octets in all (253 characters of text). -/
def DomainText (s : Bytes) : Prop := (∀ l ∈ splitDots s, LabelOk l) ∧ s.length ≤ 253

instance instDecidableDomainText (s : Bytes) : Decidable (DomainText s) := inferInstanceAs (Decidable (_ ∧ _))

theorem DomainText.nameOk {s : Bytes} (h : DomainText s) : NameOk (splitDots s) :=
  ⟨h.1, by unfold wireLen; rw [labelsLen_splitDots]; have := h.2; omega⟩

/-- RFC 2782: a label that starts with `_`, as the `_Service` and `_Proto` labels of an SRV owner
do. Only the underscore and the length are checked. -/
def ServiceLabel (l : Bytes) : Prop := l.head? = some 95 ∧ LabelOk l

instance instDecidableServiceLabel (l : Bytes) : Decidable (ServiceLabel l) := inferInstanceAs (Decidable (_ ∧ _))

theorem hostname_example : Hostname (b!"www.example.com") := by decide
theorem not_hostname_hyphen_end : ¬ Hostname (b!"a-.example.com") := by decide
theorem not_hostname_underscore : ¬ Hostname (b!"_sip._tcp.example.com") := by decide
theorem domainText_srv : DomainText (b!"_sip._tcp.example.com") := by decide
theorem dottedDecimal_ipv4 : Hostname (b!"192.168.0.10") ∧ DottedDecimal (b!"192.168.0.10") ∧
    ¬ HostName1123 (b!"192.168.0.10") := by decide

/-- Components over 255, or of four digits, are not dotted-decimal; a numeric top label is not a
host name either way. -/
theorem not_dottedDecimal : ¬ DottedDecimal (b!"999.999.999.999") ∧
    ¬ DottedDecimal (b!"0000.1.1.1") ∧ DottedDecimal (b!"010.0.0.255") ∧
    ¬ HostName1123 (b!"999.999.999.999") ∧ ¬ HostName1123 (b!"example.123") ∧
    HostName1123 (b!"example.xn--p1ai") := by decide

end DnsWire
