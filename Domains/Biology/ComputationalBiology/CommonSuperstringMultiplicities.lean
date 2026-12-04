/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.SuperstringRepeats
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Tactic.IntervalCases

/-!
# Common superstring with multiplicities

Kapun and Tsarev's Common Superstring with Multiplicities (CSM) problem: given strings
$S_1, \dots, S_n$ over an alphabet $\Sigma$ and nonnegative integers $l_c$ ($c \in \Sigma$, written
in unary), is there a string $S$ over $\Sigma$ of which every $S_i$ is a substring and in which
every symbol $c$ occurs exactly $l_c$ times, $L_c(S) = l_c$? They show that CSM is NP-hard
already for $|\Sigma| = 2$ (Theorem 1), by a reduction from the binary Shortest Common
Superstring problem (SCS): encode the symbol $0$ by the block $T_0 = 000111$ and the symbol $1$
by $T_1 = 001011$, map each string $S'_k$ to $S_k = T(S'_k)$ blockwise, and set
$l_0 = l_1 = 3 l'$ for the length bound $l'$ of the SCS instance.

The alphabet is $\{0, \dots, k - 1\}$ and strings are lists of symbols; "$x$ is a substring of
$S$" is `List.IsInfix` (`x <:+: S`), and an occurrence of $x$ in $S$ at a zero-based position
$p$ is `Cslib.Algorithms.Lean.StringMatching.MatchAt x S p`. Positions are zero-based, so the
source's positions congruent to $1$ modulo $6$ are the multiples of $6$ here.

## Main definitions

* `IsSolution`: a string with every given string as a substring and the given letter counts;
* `Instance`, `Instance.WellFormed`, `Instance.Feasible`, `csmDec`: encoded instances, with the
  multiplicities in unary, and the CSM decision problem over the alphabet $\{0, \dots, k - 1\}$
  on the canonical bitstring encoding;
* `block`, `encode`: the blocks $T_0$ and $T_1$ and the blockwise encoding $T$;
* `fromSCS`, `fromSCSBits`: the map from binary SCS instances to CSM instances, on instances and
  on bitstrings.

## Main results

* `count_encode`, `encode_infix_encode`, `block_drop_ne_take`: Lemmas 1 and 2 and the
  non-overlap property of the blocks;
* `isSolution_encode_of_superstring`, `drop_encode_eq_take_encode`, `matchAt_encode_encode`,
  `eq_encode_of_covered`, `exists_superstring_of_isSolution`: Lemmas 3–7;
* `exists_isSolution_encode_iff`: the binary SCS instance $(\{S'_k\}, l')$ and the CSM instance
  $(\{T(S'_k)\}, l_0 = l_1 = 3 l')$ have the same answer;
* `csmDec_fromSCS_iff`, `csmDec_fromSCSBits_iff`: `csmDec 2` accepts the image under `fromSCS`
  of an encoded SCS instance exactly when it is a well-formed binary SCS yes-instance, and the
  image under `fromSCSBits` of a bitstring exactly when the bitstring encodes one;
* `fromSCS_size`: the strings of `fromSCS (k, R, K)` have total length at most $6N$, and it has at
  most two unary multiplicities, each of length at most $3N$, for the total length $N$ of the
  strings of $R$.

The map `fromSCS` replaces the bound $l'$ by the minimum of $l'$ and the total length of the
strings. The concatenation of the strings is a common superstring of that length, so the answer
is unchanged, and the unary multiplicities stay linear in the size of the instance. That `fromSCS`
is computable in polynomial time on bitstrings, and hence the NP-hardness of `csmDec 2`, is not
proved here.

## References

* E. Kapun and F. Tsarev, *De Bruijn superwalk with multiplicities problem is NP-hard*,
  BMC Bioinformatics 14 (Suppl 5) (2013), S7, <https://doi.org/10.1186/1471-2105-14-S5-S7>,
  PMCID PMC3622630: section "NP-hardness proof", the definition of the problem, Theorem 1 and
  Lemmas 1–7.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities

open Cslib.Algorithms.Lean.StringMatching (MatchAt exists_matchAt_iff_isInfix
  matchAt_iff_suffix_take)
open Cslib.Bioinformatics.Assembly.SuperstringRepeats
open MetaMathlibExt

/-! ### The problem -/

/-- **Common superstrings with multiplicities.** For an alphabet size $k$ (the symbols
$0, \dots, k - 1$), a list $R$ of strings and multiplicities $l : \mathbb{N} \to \mathbb{N}$, a
string $S$ is a solution when its symbols are below $k$, every string of $R$ is a substring of
$S$, and every symbol $c < k$ occurs exactly $l_c$ times in $S$, $L_c(S) = l_c$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof", the definition of the
Common Superstring with Multiplicities problem. -/
def IsSolution (k : ℕ) (R : List (List ℕ)) (l : ℕ → ℕ) (S : List ℕ) : Prop :=
  (∀ c ∈ S, c < k) ∧ (∀ x ∈ R, x <:+: S) ∧ ∀ c < k, S.count c = l c

instance (k : ℕ) (R : List (List ℕ)) (l : ℕ → ℕ) (S : List ℕ) :
    Decidable (IsSolution k R l S) := by
  unfold IsSolution
  infer_instance

/-- **Encoded instances of the problem.** An instance is a pair of the list of strings
$S_1, \dots, S_n$ (lists of symbols) and the list of multiplicities written in unary: the entry
at position $c$ is a list of length $l_c$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof" (the integers $l_c$
are given in unary notation). -/
abbrev Instance := List (List ℕ) × List (List Bool)

namespace Instance

/-- **Multiplicities of an instance.** The multiplicity $l_c$ of a symbol $c$ is the length of
the entry at position $c$ of the list of multiplicities, and $0$ past its end.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof". -/
def mult (i : Instance) (c : ℕ) : ℕ := (i.2.getD c []).length

/-- **Well-formed instances.** Over the alphabet $\{0, \dots, k - 1\}$, an instance is well
formed when every symbol of every string is below $k$, there are exactly $k$ multiplicities, and
each is written in unary as `[true, …, true]`.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof". -/
def WellFormed (k : ℕ) (i : Instance) : Prop :=
  (∀ x ∈ i.1, ∀ c ∈ x, c < k) ∧ i.2.length = k ∧ ∀ u ∈ i.2, ∀ b ∈ u, b = true

/-- **Feasible instances.** Over the alphabet $\{0, \dots, k - 1\}$, an instance is feasible
when some string is a solution (`IsSolution`) for its strings and multiplicities.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof". -/
def Feasible (k : ℕ) (i : Instance) : Prop :=
  ∃ S, IsSolution k i.1 i.mult S

end Instance

open Classical in
/-- **Common Superstring with Multiplicities as a decision problem.** Over the alphabet
$\{0, \dots, k - 1\}$, the decision problem accepts a bitstring exactly when it decodes, under
the canonical bitstring encoding of `Instance`, to a well-formed feasible instance; it rejects
every bitstring that decodes to no instance.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof", the definition of the
Common Superstring with Multiplicities problem. -/
noncomputable def csmDec (k : ℕ) : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (i.WellFormed k ∧ i.Feasible k)
  | none => false

/-- **The decision problem on encoded instances.** Over the alphabet $\{0, \dots, k - 1\}$, the
decision problem `csmDec k` accepts the canonical encoding of an instance exactly when the
instance is well formed and feasible.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof". -/
theorem csmDec_bitEncode (k : ℕ) (i : Instance) :
    csmDec k (BitstringEncoding.bitEncode i) = true ↔ i.WellFormed k ∧ i.Feasible k := by
  simp [csmDec, BitstringEncoding.bitDecode_bitEncode]

/-! ### The block code -/

/-- **The blocks $T_0$ and $T_1$.** The block of the symbol $0$ is $T_0 = 000111$, and the block
of every other symbol is $T_1 = 001011$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1, the strings $T_0$ and $T_1$. -/
def block : ℕ → List ℕ
  | 0 => [0, 0, 0, 1, 1, 1]
  | _ + 1 => [0, 0, 1, 0, 1, 1]

/-- **The blockwise encoding $T$.** The encoding of a string $c_1 c_2 \cdots c_m$ is the
concatenation $T(c_1 c_2 \cdots c_m) = T_{c_1} T_{c_2} \cdots T_{c_m}$ of the blocks of its
symbols.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1, the map $T$. -/
def encode (s : List ℕ) : List ℕ := s.flatMap block

private theorem length_block (c : ℕ) : (block c).length = 6 := by
  cases c <;> rfl

private theorem encode_nil : encode [] = [] := rfl

private theorem encode_cons (c : ℕ) (s : List ℕ) : encode (c :: s) = block c ++ encode s := by
  simp [encode, List.flatMap_cons]

private theorem encode_append (s t : List ℕ) : encode (s ++ t) = encode s ++ encode t := by
  simp [encode, List.flatMap_append]

private theorem length_encode (s : List ℕ) : (encode s).length = 6 * s.length := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [encode_cons, List.length_append, length_block, ih, List.length_cons]
    omega

private theorem lt_two_of_mem_block {c a : ℕ} (h : a ∈ block c) : a < 2 := by
  cases c <;> simp [block] at h <;> omega

private theorem lt_two_of_mem_encode {s : List ℕ} {a : ℕ} (h : a ∈ encode s) : a < 2 := by
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp h
  exact lt_two_of_mem_block hc

/-- **Lemma 1: letter counts of an encoding.** For every string $s$, the encoding $T(s)$ has
$3|s|$ zeros and $3|s|$ ones: $L_0(T(s)) = L_1(T(s)) = 3|s|$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 1. -/
theorem count_encode (s : List ℕ) :
    (encode s).count 0 = 3 * s.length ∧ (encode s).count 1 = 3 * s.length := by
  induction s with
  | nil => simp [encode_nil]
  | cons c s ih =>
    rw [encode_cons, List.count_append, List.count_append, ih.1, ih.2, List.length_cons]
    cases c <;> exact ⟨by simp [block]; omega, by simp [block]; omega⟩

/-- **Lemma 2: encodings preserve substrings.** If a string $s$ is a substring of a string
$t$, then $T(s)$ is a substring of $T(t)$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 2. -/
theorem encode_infix_encode {s t : List ℕ} (h : s <:+: t) : encode s <:+: encode t := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨encode a, encode b, by rw [encode_append, encode_append]⟩

/-- **The blocks do not overlap.** No nonempty proper suffix of a block equals the prefix of the
same length of a block: for symbols $a$ and $b$ and $0 < r < 6$, the last $6 - r$ symbols of the
block of $a$ differ from the first $6 - r$ symbols of the block of $b$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1 (the strings $T_0$ and $T_1$ do
not overlap). -/
theorem block_drop_ne_take (a b : ℕ) {r : ℕ} (h0 : 0 < r) (h6 : r < 6) :
    (block a).drop r ≠ (block b).take (6 - r) := by
  rcases a with _ | a <;> rcases b with _ | b <;> interval_cases r <;> simp [block]

/- An occurrence at a position, read off entrywise. -/
private theorem matchAt_iff_getElem? {p t : List ℕ} {k : ℕ} :
    MatchAt p t k ↔ k + p.length ≤ t.length ∧ ∀ m < p.length, t[k + m]? = p[m]? := by
  constructor
  · rintro ⟨hk, hp⟩
    have hl := hp.length_le
    rw [List.length_drop] at hl
    refine ⟨by omega, fun m hm => ?_⟩
    rw [← List.getElem?_drop, List.prefix_iff_getElem?.mp hp m hm, List.getElem?_eq_getElem hm]
  · rintro ⟨hl, h⟩
    refine ⟨by omega, List.prefix_iff_getElem?.mpr fun m hm => ?_⟩
    rw [List.getElem?_drop, h m hm, List.getElem?_eq_getElem hm]

/- The entry `6 j + r` of an encoding is the entry `r` of the block of its `j`-th symbol. -/
private theorem getElem?_encode (s : List ℕ) (j : ℕ) {r : ℕ} (hr : r < 6) :
    (encode s)[6 * j + r]? = s[j]?.bind fun c => (block c)[r]? := by
  induction s generalizing j with
  | nil => simp [encode_nil]
  | cons c s ih =>
    rw [encode_cons]
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by rw [length_block]; omega)]
      simp
    | succ j =>
      rw [List.getElem?_append_right (by rw [length_block]; omega), length_block,
        show 6 * (j + 1) + r - 6 = 6 * j + r by omega, ih]
      simp

/- Alignment step: a block occurring in `S` at a position `p` inside or right after an
occurrence of an encoding at `q` starts a multiple of `6` after `q`. -/
private theorem dvd_sub_of_matchAt {S z : List ℕ} {c q p : ℕ} (hz : MatchAt (encode z) S q)
    (hc : MatchAt (block c) S p) (hqp : q ≤ p) (hpz : p ≤ q + 6 * z.length) : 6 ∣ p - q := by
  rw [matchAt_iff_getElem?] at hz hc
  rw [length_encode] at hz
  rw [length_block] at hc
  by_contra hd
  have hr0 : 0 < (p - q) % 6 := by omega
  have hj : (p - q) / 6 < z.length := by omega
  have key : ∀ t < 6 - (p - q) % 6,
      (block z[(p - q) / 6])[(p - q) % 6 + t]? = (block c)[t]? := by
    intro t ht
    have h1 := hc.2 t (by omega)
    have h2 := hz.2 (6 * ((p - q) / 6) + ((p - q) % 6 + t)) (by omega)
    rw [getElem?_encode z _ (by omega), List.getElem?_eq_getElem hj, Option.bind_some] at h2
    rw [← h2, ← h1]
    congr 1
    omega
  apply block_drop_ne_take z[(p - q) / 6] c hr0 (by omega)
  apply List.ext_getElem?
  intro t
  rw [List.getElem?_drop]
  by_cases ht : t < 6 - (p - q) % 6
  · rw [List.getElem?_take_of_lt ht]
    exact key t ht
  · rw [List.getElem?_eq_none (by rw [length_block]; omega),
      List.getElem?_eq_none (by rw [List.length_take, length_block]; omega)]

private theorem take_encode (s : List ℕ) (k : ℕ) : (encode s).take (6 * k) = encode (s.take k) := by
  induction s generalizing k with
  | nil => simp [encode_nil]
  | cons c s ih =>
    cases k with
    | zero => simp [encode_nil]
    | succ k =>
      rw [encode_cons, List.take_append, List.take_of_length_le (by rw [length_block]; omega),
        length_block, show 6 * (k + 1) - 6 = 6 * k by omega, ih, List.take_succ_cons,
        encode_cons]

private theorem drop_encode (s : List ℕ) (k : ℕ) : (encode s).drop (6 * k) = encode (s.drop k) := by
  induction s generalizing k with
  | nil => simp [encode_nil]
  | cons c s ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [encode_cons, List.drop_append, List.drop_of_length_le (by rw [length_block]; omega),
        length_block, show 6 * (k + 1) - 6 = 6 * k by omega, ih, List.drop_succ_cons,
        List.nil_append]

private theorem block_inj {a b : ℕ} (ha : a < 2) (hb : b < 2) (h : block a = block b) :
    a = b := by
  interval_cases a <;> interval_cases b <;> simp_all [block]

/- On binary strings, the encoding reflects prefixes. -/
private theorem prefix_of_encode_prefix_encode {s t : List ℕ} (hs : ∀ c ∈ s, c < 2)
    (ht : ∀ c ∈ t, c < 2) (h : encode s <+: encode t) : s <+: t := by
  induction s generalizing t with
  | nil => exact List.nil_prefix
  | cons a s ih =>
    cases t with
    | nil =>
      rw [encode_cons, encode_nil, List.prefix_nil] at h
      have := congrArg List.length h
      rw [List.length_append, length_block] at this
      simp at this
    | cons b t =>
      rw [encode_cons, encode_cons] at h
      have hab : block a = block b := by
        have h6 := h.take 6
        rw [List.take_left' (length_block a), List.take_left' (length_block b)] at h6
        exact h6.eq_of_length (by rw [length_block, length_block])
      obtain rfl := block_inj (hs a (by simp)) (ht b (by simp)) hab
      rw [List.prefix_append_right_inj] at h
      exact (List.prefix_cons_inj a).mpr
        (ih (fun c hc => hs c (by simp [hc])) (fun c hc => ht c (by simp [hc])) h)

private theorem eq_of_encode_eq_encode {s t : List ℕ} (hs : ∀ c ∈ s, c < 2)
    (ht : ∀ c ∈ t, c < 2) (h : encode s = encode t) : s = t :=
  (prefix_of_encode_prefix_encode hs ht (h ▸ List.prefix_refl _)).eq_of_length (by
    have := congrArg List.length h
    rw [length_encode, length_encode] at this
    omega)

/-- **Lemma 4: overlaps of encodings are aligned.** Let $s$ and $t$ be binary strings, let $n$
be at most the lengths of $T(s)$ and $T(t)$, and let the suffix of $T(s)$ of length $n$ equal the
prefix of $T(t)$ of length $n$. Then $n$ is a multiple of $6$, and the suffix of $s$ of length
$n / 6$ equals the prefix of $t$ of length $n / 6$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 4. -/
theorem drop_encode_eq_take_encode {s t : List ℕ} (hs : ∀ c ∈ s, c < 2) (ht : ∀ c ∈ t, c < 2)
    {n : ℕ} (hns : n ≤ (encode s).length) (hnt : n ≤ (encode t).length)
    (h : (encode s).drop ((encode s).length - n) = (encode t).take n) :
    6 ∣ n ∧ s.drop (s.length - n / 6) = t.take (n / 6) := by
  rw [length_encode] at hns h
  rw [length_encode] at hnt
  have h6 : 6 ∣ n := by
    rcases t with _ | ⟨b, t⟩
    · simp at hnt
      omega
    have hz : MatchAt (encode s) (encode s ++ (encode (b :: t)).drop n) 0 :=
      ⟨Nat.zero_le _, by rw [List.drop_zero]; exact List.prefix_append _ _⟩
    have hdrop : (encode s ++ (encode (b :: t)).drop n).drop (6 * s.length - n) =
        encode (b :: t) := by
      rw [List.drop_append, h, length_encode,
        show 6 * s.length - n - 6 * s.length = 0 by omega, List.drop_zero,
        List.take_append_drop]
    have hb : MatchAt (block b) (encode s ++ (encode (b :: t)).drop n) (6 * s.length - n) := by
      refine ⟨by rw [List.length_append, length_encode]; omega, ?_⟩
      rw [hdrop, encode_cons]
      exact List.prefix_append _ _
    have := dvd_sub_of_matchAt hz hb (Nat.zero_le _) (by omega)
    omega
  refine ⟨h6, ?_⟩
  obtain ⟨k, rfl⟩ := h6
  rw [Nat.mul_div_cancel_left k (by norm_num)]
  apply eq_of_encode_eq_encode (fun c hc => hs c (List.mem_of_mem_drop hc))
    (fun c hc => ht c (List.mem_of_mem_take hc))
  rw [← drop_encode, ← take_encode, Nat.mul_sub, ← h]

/-- **Lemma 5: occurrences of an encoding in an encoding are aligned.** Let $s$ and $t$ be
binary strings with $s$ nonempty. Every occurrence of $T(s)$ in $T(t)$ starts at a zero-based
position $p$ that is a multiple of $6$, and then $s$ occurs in $t$ at position $p / 6$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 5 (with one-based positions $6k + 1$ and
$k + 1$). -/
theorem matchAt_encode_encode {s t : List ℕ} (hs : ∀ c ∈ s, c < 2) (ht : ∀ c ∈ t, c < 2)
    (hne : s ≠ []) {p : ℕ} (h : MatchAt (encode s) (encode t) p) :
    6 ∣ p ∧ MatchAt s t (p / 6) := by
  obtain ⟨a, s', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hb : MatchAt (block a) (encode t) p :=
    ⟨h.1, (List.prefix_append _ _).trans (encode_cons a s' ▸ h.2)⟩
  have hp := h.1
  rw [length_encode] at hp
  have h6 := dvd_sub_of_matchAt (z := t) ⟨Nat.zero_le _, List.prefix_refl _⟩ hb (Nat.zero_le _)
    (by omega)
  rw [Nat.sub_zero] at h6
  refine ⟨h6, ?_⟩
  obtain ⟨k, rfl⟩ := h6
  rw [Nat.mul_div_cancel_left k (by norm_num)]
  refine ⟨by omega, prefix_of_encode_prefix_encode hs
    (fun c hc => ht c (List.mem_of_mem_drop hc)) ?_⟩
  rw [← drop_encode]
  exact h.2

/- A string whose consecutive blocks of six are blocks of binary symbols is an encoding. -/
private theorem exists_eq_encode {S : List ℕ} (n : ℕ) (hn : S.length = 6 * n)
    (h : ∀ j < n, ∃ c < 2, ∀ r < 6, S[6 * j + r]? = (block c)[r]?) :
    ∃ w, (∀ c ∈ w, c < 2) ∧ S = encode w := by
  induction n generalizing S with
  | zero =>
    exact ⟨[], by simp, by rw [encode_nil]; exact List.eq_nil_of_length_eq_zero hn⟩
  | succ n ih =>
    obtain ⟨c, hc, hcS⟩ := h 0 (by omega)
    obtain ⟨w, hw, hS'⟩ := ih (S := S.drop 6) (by rw [List.length_drop]; omega)
      fun j hj => by
        obtain ⟨c', hc', h'⟩ := h (j + 1) (by omega)
        refine ⟨c', hc', fun r hr => ?_⟩
        rw [List.getElem?_drop, ← h' r hr]
        congr 1
        omega
    refine ⟨c :: w, fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hc
      · exact hw a ha
    · have htake : S.take 6 = block c := List.ext_getElem? fun r => by
        by_cases hr : r < 6
        · rw [List.getElem?_take_of_lt hr]
          simpa using hcS r hr
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
            List.getElem?_eq_none (by rw [length_block]; omega)]
      rw [encode_cons, ← htake, ← hS', List.take_append_drop]

/-- **Lemma 6: covered superstrings of encodings decode.** Let $R$ be a list of binary strings
and let $S$ be a string each of whose positions lies in an occurrence in $S$ of the encoding
$T(x)$ of some $x \in R$. Then every occurrence in $S$ of the encoding of a nonempty string of
$R$ starts at a zero-based position that is a multiple of $6$, the length of $S$ is a multiple of
$6$, and $S = T(w)$ for a binary string $w$ such that, whenever $T(x)$ occurs in $S$ at position
$p$ for $x \in R$, the string $x$ occurs in $w$ at position $p / 6$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 6 (with one-based positions congruent to $1$
modulo $6$, and $i_k = 6 i'_k - 5$). -/
theorem eq_encode_of_covered {R : List (List ℕ)} (hR : ∀ x ∈ R, ∀ c ∈ x, c < 2) {S : List ℕ}
    (hS : ∀ i < S.length, ∃ x ∈ R, ∃ p, MatchAt (encode x) S p ∧ p ≤ i ∧ i < p + 6 * x.length) :
    (∀ x ∈ R, x ≠ [] → ∀ p, MatchAt (encode x) S p → 6 ∣ p) ∧ 6 ∣ S.length ∧
      ∃ w, (∀ c ∈ w, c < 2) ∧ S = encode w ∧
        ∀ x ∈ R, ∀ p, MatchAt (encode x) S p → MatchAt x w (p / 6) := by
  have halign : ∀ p, ∀ x ∈ R, x ≠ [] → MatchAt (encode x) S p → 6 ∣ p := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro x hx hne hm
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact dvd_zero 6
      obtain ⟨a, x', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hlen := hm.1
      have hm' := (matchAt_iff_getElem?.mp hm).1
      rw [length_encode, List.length_cons] at hm'
      obtain ⟨z, hz, q, hq, hqp, hpq⟩ := hS (p - 1) (by omega)
      have hzne : z ≠ [] := by
        rintro rfl
        simp at hpq
        omega
      have h6q := ih q (by omega) z hz hzne hq
      have hb : MatchAt (block a) S p :=
        ⟨hm.1, (List.prefix_append _ _).trans (encode_cons a x' ▸ hm.2)⟩
      have := dvd_sub_of_matchAt hq hb (by omega) (by omega)
      omega
  -- every block of six of `S` is a block of a binary symbol
  have hblock : ∀ j, 6 * j < S.length → ∃ c < 2, ∀ r < 6, S[6 * j + r]? = (block c)[r]? := by
    intro j hj
    obtain ⟨z, hz, q, hq, hqj, hjq⟩ := hS (6 * j) hj
    have hzne : z ≠ [] := by
      rintro rfl
      simp at hjq
      omega
    have h6q := halign q z hz hzne hq
    have hzb : (6 * j - q) / 6 < z.length := by omega
    refine ⟨z[(6 * j - q) / 6], hR z hz _ (List.getElem_mem _), fun r hr => ?_⟩
    have h2 := (matchAt_iff_getElem?.mp hq).2 (6 * ((6 * j - q) / 6) + r)
      (by rw [length_encode]; omega)
    rw [getElem?_encode z _ hr, List.getElem?_eq_getElem hzb, Option.bind_some] at h2
    rw [← h2]
    congr 1
    omega
  have hlen6 : 6 ∣ S.length := by
    rcases Nat.eq_zero_or_pos S.length with h0 | hpos
    · rw [h0]
      exact dvd_zero 6
    obtain ⟨z, hz, q, hq, hqi, hiq⟩ := hS (S.length - 1) (by omega)
    have hzne : z ≠ [] := by
      rintro rfl
      simp at hiq
      omega
    have h6q := halign q z hz hzne hq
    have hend := (matchAt_iff_getElem?.mp hq).1
    rw [length_encode] at hend
    omega
  obtain ⟨w, hw, hSw⟩ := exists_eq_encode (S.length / 6) (by omega)
    fun j hj => hblock j (by omega)
  refine ⟨fun x hx hne p hm => halign p x hx hne hm, hlen6, w, hw, hSw, fun x hx p hm => ?_⟩
  rcases eq_or_ne x [] with rfl | hne
  · have hp := hm.1
    rw [hSw, length_encode] at hp
    exact ⟨by omega, List.nil_prefix⟩
  · rw [hSw] at hm
    exact (matchAt_encode_encode (hR x hx) hw hne hm).2

/- Every position of a shortest common superstring lies in an occurrence of one of the strings:
deleting an uncovered position would leave a shorter common superstring. -/
private theorem covered_of_isShortestCommonSuperstring {F : Finset (List ℕ)} {g : List ℕ}
    (hg : IsShortestCommonSuperstring F g) :
    ∀ i < g.length, ∃ s ∈ F, ∃ p, MatchAt s g p ∧ p ≤ i ∧ i < p + s.length := by
  intro i hi
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hsup : IsCommonSuperstring F (g.eraseIdx i) := by
    intro s hs
    obtain ⟨p, hp⟩ := (exists_matchAt_iff_isInfix s g).mpr (hg.1 s hs)
    rw [List.eraseIdx_eq_take_drop_succ]
    by_cases hpi : p ≤ i
    · have hend := hcon s hs p hp hpi
      have h1 := ((matchAt_iff_suffix_take s g p).mp hp).2
      have h2 : g.take (p + s.length) <+: g.take i := List.take_prefix_take_left hend
      exact (h1.isInfix.trans h2.isInfix).trans (List.prefix_append _ _).isInfix
    · have h1 : s <+: (g.drop (i + 1)).drop (p - (i + 1)) := by
        rw [List.drop_drop, show i + 1 + (p - (i + 1)) = p by omega]
        exact hp.2
      exact (h1.isInfix.trans (List.drop_suffix _ _).isInfix).trans
        (List.suffix_append _ _).isInfix
  have := hg.2 _ hsup
  rw [List.length_eraseIdx_of_lt hi] at this
  omega

/- A binary string has as many entries as zeros and ones together. -/
private theorem length_eq_count_add_count {S : List ℕ} (hS : ∀ c ∈ S, c < 2) :
    S.length = S.count 0 + S.count 1 := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    have ha := hS a (by simp)
    rw [List.length_cons, List.count_cons, List.count_cons,
      ih fun c hc => hS c (by simp [hc])]
    interval_cases a <;> simp <;> omega

/-- **Lemma 3: superstrings give solutions.** Let $R$ be a list of strings and $K$ a natural
number. If a string $w$ of length at most $K$ has every string of $R$ as a substring, then the
encoding $T(w 0^{K - |w|})$ of $w$ padded with zeros to length $K$ solves the CSM instance over
$\{0, 1\}$ with strings $T(x)$ ($x \in R$) and multiplicities $l_0 = l_1 = 3K$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 3. -/
theorem isSolution_encode_of_superstring {R : List (List ℕ)} {K : ℕ} {w : List ℕ}
    (hK : w.length ≤ K) (hR : ∀ x ∈ R, x <:+: w) :
    IsSolution 2 (R.map encode) (fun _ => 3 * K)
      (encode (w ++ List.replicate (K - w.length) 0)) := by
  have hl : (w ++ List.replicate (K - w.length) 0).length = K := by
    rw [List.length_append, List.length_replicate]
    omega
  refine ⟨fun c hc => lt_two_of_mem_encode hc, fun y hy => ?_, fun c hc => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact encode_infix_encode ((hR x hx).trans (List.prefix_append _ _).isInfix)
  · interval_cases c
    · rw [(count_encode _).1, hl]
    · rw [(count_encode _).2, hl]

/-- **Lemma 7: solutions give superstrings.** Let $R$ be a list of binary strings and $K$ a
natural number. If the CSM instance over $\{0, 1\}$ with strings $T(x)$ ($x \in R$) and
multiplicities $l_0 = l_1 = 3K$ has a solution, then some binary string of length at most $K$ has
every string of $R$ as a substring.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Lemma 7. -/
theorem exists_superstring_of_isSolution {R : List (List ℕ)} (hR : ∀ x ∈ R, ∀ c ∈ x, c < 2)
    {K : ℕ} {S : List ℕ} (hS : IsSolution 2 (R.map encode) (fun _ => 3 * K) S) :
    ∃ w, (∀ c ∈ w, c < 2) ∧ w.length ≤ K ∧ ∀ x ∈ R, x <:+: w := by
  have hlen : S.length = 6 * K := by
    have h0 : S.count 0 = 3 * K := hS.2.2 0 (by omega)
    have h1 : S.count 1 = 3 * K := hS.2.2 1 (by omega)
    rw [length_eq_count_add_count hS.1, h0, h1]
    omega
  obtain ⟨g, hg⟩ := exists_isShortestCommonSuperstring ((R.map encode).toFinset)
  have hgS : g.length ≤ S.length := hg.2 S fun s hs => hS.2.1 s (List.mem_toFinset.mp hs)
  have hcov := covered_of_isShortestCommonSuperstring hg
  obtain ⟨-, -, w, hw, rfl, hocc⟩ := eq_encode_of_covered hR (S := g) fun i hi => by
    obtain ⟨s, hs, p, hp, h1, h2⟩ := hcov i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact ⟨x, hx, p, hp, h1, by rwa [length_encode] at h2⟩
  refine ⟨w, hw, ?_, fun x hx => ?_⟩
  · rw [length_encode] at hgS
    omega
  · obtain ⟨p, hp⟩ := (exists_matchAt_iff_isInfix _ _).mpr
      (hg.1 (encode x) (List.mem_toFinset.mpr (List.mem_map_of_mem hx)))
    exact (exists_matchAt_iff_isInfix _ _).mp ⟨_, hocc x hx p hp⟩

/-- **Binary SCS and CSM instances have the same answer.** Let $R$ be a list of binary strings
and $K$ a natural number. The CSM instance over $\{0, 1\}$ with strings $T(x)$ ($x \in R$) and
multiplicities $l_0 = l_1 = 3K$ has a solution if and only if some binary string of length at
most $K$ has every string of $R$ as a substring.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1 (Lemmas 3 and 7). -/
theorem exists_isSolution_encode_iff {R : List (List ℕ)} (hR : ∀ x ∈ R, ∀ c ∈ x, c < 2)
    (K : ℕ) :
    (∃ S, IsSolution 2 (R.map encode) (fun _ => 3 * K) S) ↔
      ∃ w, (∀ c ∈ w, c < 2) ∧ w.length ≤ K ∧ ∀ x ∈ R, x <:+: w := by
  constructor
  · rintro ⟨S, hS⟩
    exact exists_superstring_of_isSolution hR hS
  · rintro ⟨w, -, hK, hw⟩
    exact ⟨_, isSolution_encode_of_superstring hK hw⟩

/-! ### The map from binary Shortest Common Superstring -/

/-- **The CSM instance of a binary SCS instance.** A Shortest Common Superstring instance
$(k, R, K)$ (alphabet size $k$, strings $R$, length bound $K$) with $k = 2$, binary strings and
$K > 0$ is mapped to the CSM instance with strings $T(x)$ ($x \in R$) and multiplicities
$l_0 = l_1 = 3 \min(K, N)$ in unary, where $N$ is the total length of the strings of $R$; every
other instance is mapped to the instance with no strings and no multiplicities.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1 ($S_k = T(S'_k)$ and
$l_0 = l_1 = 3l'$, here with $l' = \min(K, N)$). -/
def fromSCS (i : ℕ × List (List ℕ) × ℕ) : Instance :=
  if i.1 = 2 ∧ (∀ x ∈ i.2.1, ∀ c ∈ x, c < 2) ∧ 0 < i.2.2 then
    (i.2.1.map encode,
      List.replicate 2 (List.replicate (3 * min i.2.2 (i.2.1.map List.length).sum) true))
  else ([], [])

/-- **Size of the CSM instance.** For every SCS instance $(k, R, K)$ whose strings have total
length $N$, the strings of `fromSCS (k, R, K)` have total length at most $6N$, and it has at most
two multiplicities, each of length at most $3N$ in unary.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1. -/
theorem fromSCS_size (i : ℕ × List (List ℕ) × ℕ) :
    ((fromSCS i).1.map List.length).sum ≤ 6 * (i.2.1.map List.length).sum ∧
      (fromSCS i).2.length ≤ 2 ∧
        ∀ u ∈ (fromSCS i).2, u.length ≤ 3 * (i.2.1.map List.length).sum := by
  unfold fromSCS
  split_ifs
  · refine ⟨le_of_eq ?_, by simp, fun u hu => ?_⟩
    · rw [List.map_map]
      have : (List.length ∘ encode) = fun x => 6 * x.length := funext fun x => length_encode x
      rw [this, List.sum_map_mul_left]
    · rw [List.eq_of_mem_replicate hu, List.length_replicate]
      exact Nat.mul_le_mul_left 3 (min_le_right _ _)
  · simp

/- The cap `min K N` does not change the binary SCS answer. -/
private theorem exists_superstring_min_iff {R : List (List ℕ)} (hR : ∀ x ∈ R, ∀ c ∈ x, c < 2)
    (K : ℕ) :
    (∃ w, (∀ c ∈ w, c < 2) ∧ w.length ≤ min K (R.map List.length).sum ∧ ∀ x ∈ R, x <:+: w) ↔
      ∃ w, (∀ c ∈ w, c < 2) ∧ w.length ≤ K ∧ ∀ x ∈ R, x <:+: w := by
  constructor
  · rintro ⟨w, hw, hK, hx⟩
    exact ⟨w, hw, le_trans hK (min_le_left _ _), hx⟩
  · rintro ⟨w, hw, hK, hx⟩
    by_cases hN : w.length ≤ (R.map List.length).sum
    · exact ⟨w, hw, le_min hK hN, hx⟩
    · refine ⟨R.flatten, fun c hc => ?_, ?_, fun x hx => List.infix_of_mem_flatten hx⟩
      · obtain ⟨x, hx, hcx⟩ := List.mem_flatten.mp hc
        exact hR x hx c hcx
      · rw [List.length_flatten]
        omega

/- Solutions only read the multiplicities of the symbols of the alphabet. -/
private theorem isSolution_congr {k : ℕ} {R : List (List ℕ)} {l l' : ℕ → ℕ}
    (h : ∀ c < k, l c = l' c) (S : List ℕ) : IsSolution k R l S ↔ IsSolution k R l' S := by
  unfold IsSolution
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun c hc => ?_
  rw [h c hc]

/-- **The map from binary SCS preserves the answer.** For every Shortest Common Superstring
instance $(k, R, K)$, the CSM decision problem over $\{0, 1\}$ accepts the encoding of
`fromSCS (k, R, K)` if and only if the instance is a well-formed binary SCS yes-instance: every
symbol of every string of $R$ is below $k$, $K > 0$ and $k = 2$, and some string over
$\{0, \dots, k - 1\}$ of length at most $K$ has every string of $R$ as a substring.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 1 and its proof (Lemmas 3 and 7). -/
theorem csmDec_fromSCS_iff (i : ℕ × List (List ℕ) × ℕ) :
    csmDec 2 (BitstringEncoding.bitEncode (fromSCS i)) = true ↔
      (((∀ x ∈ i.2.1, ∀ c ∈ x, c < i.1) ∧ 0 < i.2.2) ∧ i.1 = 2) ∧
        ∃ w : List ℕ, (∀ c ∈ w, c < i.1) ∧ w.length ≤ i.2.2 ∧ ∀ x ∈ i.2.1, x <:+: w := by
  obtain ⟨k, R, K⟩ := i
  rw [csmDec_bitEncode]
  by_cases h : k = 2 ∧ (∀ x ∈ R, ∀ c ∈ x, c < 2) ∧ 0 < K
  · obtain ⟨rfl, hR, hK⟩ := h
    have hf : fromSCS (2, R, K) = (R.map encode,
        List.replicate 2 (List.replicate (3 * min K (R.map List.length).sum) true)) := by
      unfold fromSCS
      exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hR, hK⟩)
    have hwf : (fromSCS (2, R, K)).WellFormed 2 := by
      rw [hf]
      refine ⟨fun y hy c hc => ?_, by simp, fun u hu b hb => ?_⟩
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
        exact lt_two_of_mem_encode hc
      · rw [List.eq_of_mem_replicate hu] at hb
        exact List.eq_of_mem_replicate hb
    have hmult : ∀ c < 2, (fromSCS (2, R, K)).mult c = 3 * min K (R.map List.length).sum := by
      intro c hc
      rw [hf]
      interval_cases c <;> simp [Instance.mult]
    simp only [hwf, true_and, Instance.Feasible]
    rw [show (fromSCS (2, R, K)).1 = R.map encode by rw [hf]]
    simp only [isSolution_congr hmult]
    rw [exists_isSolution_encode_iff hR, exists_superstring_min_iff hR]
    exact ⟨fun h => ⟨⟨⟨hR, hK⟩, by trivial⟩, h⟩, fun h => h.2⟩
  · have hf : fromSCS (k, R, K) = ([], []) := by
      unfold fromSCS
      exact ite_eq_right_of_eq_false _ _ (eq_false h)
    rw [hf]
    constructor
    · rintro ⟨⟨-, hlen, -⟩, -⟩
      simp at hlen
    · rintro ⟨⟨⟨hR, hK⟩, rfl⟩, -⟩
      exact absurd ⟨rfl, hR, hK⟩ h

/-- **The map from binary SCS on bitstrings.** A bitstring that decodes to a Shortest Common
Superstring instance $(k, R, K)$ is mapped to the encoding of `fromSCS (k, R, K)`; every other
bitstring is mapped to the encoding of the instance with no strings and no multiplicities.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1. -/
def fromSCSBits (x : List Bool) : List Bool :=
  match BitstringEncoding.bitDecode (α := ℕ × List (List ℕ) × ℕ) x with
  | some i => BitstringEncoding.bitEncode (fromSCS i)
  | none => BitstringEncoding.bitEncode (([], []) : Instance)

/-- **The map from binary SCS preserves the answer on every bitstring.** For every bitstring
$x$, the CSM decision problem over $\{0, 1\}$ accepts `fromSCSBits x` if and only if $x$ decodes
to a Shortest Common Superstring instance $(k, R, K)$ that is a well-formed binary yes-instance:
every symbol of every string of $R$ is below $k$, $K > 0$ and $k = 2$, and some string over
$\{0, \dots, k - 1\}$ of length at most $K$ has every string of $R$ as a substring.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 1 and its proof. -/
theorem csmDec_fromSCSBits_iff (x : List Bool) :
    csmDec 2 (fromSCSBits x) = true ↔
      ∃ i : ℕ × List (List ℕ) × ℕ, BitstringEncoding.bitDecode x = some i ∧
        (((∀ y ∈ i.2.1, ∀ c ∈ y, c < i.1) ∧ 0 < i.2.2) ∧ i.1 = 2) ∧
          ∃ w : List ℕ, (∀ c ∈ w, c < i.1) ∧ w.length ≤ i.2.2 ∧ ∀ y ∈ i.2.1, y <:+: w := by
  unfold fromSCSBits
  rcases hx : BitstringEncoding.bitDecode (α := ℕ × List (List ℕ) × ℕ) x with _ | i
  · simp only [csmDec_bitEncode, reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨⟨-, hlen, -⟩, -⟩
    simp at hlen
  · simp only [csmDec_fromSCS_iff, Option.some.injEq]
    exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩

end Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities
