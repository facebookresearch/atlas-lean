/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.HQC

/-!
# Fixed-weight support sampling in HQC

HQC's sampler without rejection maps `w` fixed-width words to `w` distinct positions in
`{0, …, n - 1}`: word `i` gives the candidate `i + ⌊a_i (n - i) / 2^b⌋`, and the candidates are then
corrected in descending index order, a candidate already taken by a later corrected entry being
replaced by its own index. The positions are returned as the indicator vector of weight `w`.

## References

[P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleSupport2 and
ComputeVectorFromSupport, pp. 16–19)][gaborit2026hqc]
-/

@[expose] public section

namespace Cslib.Crypto.HQC

/-- **Candidate position of HQC's fixed-weight sampler.** For a length `n`, a word width `b`, a
word `a` and an index `i`, the candidate position is `i + ⌊a (n - i) / 2^b⌋`, with natural-number
subtraction and floor division.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleSupport2,
line 5, p. 19)][gaborit2026hqc]; the specification takes `b = 32`. -/
def fixedWeightCandidate (n b a i : ℕ) : ℕ :=
  i + a * (n - i) / 2 ^ b

/-- **Corrected positions of HQC's fixed-weight sampler from an index on.** For a length `n`, a word
width `b`, a starting index `i` and words `a_i, a_{i+1}, …` given as a list, the corrected positions
in index order: the entries after the first are the corrected positions of the remaining words
from index `i + 1`, and the first is the candidate of `a_i` at index `i`, replaced by `i` when it
equals one of those later corrected positions.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleSupport2,
lines 4–13, p. 19)][gaborit2026hqc]. -/
def fixedWeightSupportFrom (n b : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, a :: as =>
    let rest := fixedWeightSupportFrom n b (i + 1) as
    (if fixedWeightCandidate n b a i ∈ rest then i else fixedWeightCandidate n b a i) :: rest

/-- **Support sampled by HQC's fixed-weight sampler.** For a length `n`, a word width `b` and words
`a_0, …, a_{w-1}` given as a list, the support is the list `c'_0, …, c'_{w-1}` obtained from the
candidates `c_i = i + ⌊a_i (n - i) / 2^b⌋` by scanning the indices in descending order and
replacing `c_i` by `i` when it equals one of the already corrected entries `c'_j` with `j > i`.

The specification draws the words from its extendable-output function, four bytes each, so that
`b = 32`; here the words are given.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleSupport2,
p. 19)][gaborit2026hqc]. -/
def fixedWeightSupport (n b : ℕ) (as : List ℕ) : List ℕ :=
  fixedWeightSupportFrom n b 0 as

/-- **Fixed-weight vector sampled by HQC.** For a length `n`, a word width `b` and words
`a_0, …, a_{w-1}` given as a list, the indicator vector in `F₂^n` of the positions of
`fixedWeightSupport n b [a_0, …, a_{w-1}]`: coordinate `k` is `1` exactly when `k` is one of them.
The specification packs this vector into `⌈n/8⌉` bytes, position `p` being bit `p mod 8` of byte
`⌊p/8⌋`.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleFixedWeightVect,
SampleSupport2 and ComputeVectorFromSupport, pp. 17–19)][gaborit2026hqc]. -/
def fixedWeightVector (n b : ℕ) (as : List ℕ) : Word n :=
  fun k => if k.val ∈ fixedWeightSupport n b as then 1 else 0

private lemma fixedWeightCandidate_mem {n b a i : ℕ} (hi : i < n) (ha : a < 2 ^ b) :
    i ≤ fixedWeightCandidate n b a i ∧ fixedWeightCandidate n b a i < n := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hpos : 0 < n - i := Nat.sub_pos_of_lt hi
  have hlt : a * (n - i) / 2 ^ b < n - i :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right ha hpos)
  unfold fixedWeightCandidate
  omega

private lemma fixedWeightSupportFrom_spec (n b : ℕ) :
    ∀ (as : List ℕ) (i : ℕ), i + as.length ≤ n → (∀ a ∈ as, a < 2 ^ b) →
      (∀ x ∈ fixedWeightSupportFrom n b i as, i ≤ x ∧ x < n) ∧
        (fixedWeightSupportFrom n b i as).Nodup ∧
        (fixedWeightSupportFrom n b i as).length = as.length := by
  intro as
  induction as with
  | nil => intro i _ _; simp [fixedWeightSupportFrom]
  | cons a as ih =>
    intro i hlen ha
    simp only [List.length_cons] at hlen
    obtain ⟨hb, hnd, hl⟩ := ih (i + 1) (by omega) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have hc := fixedWeightCandidate_mem (b := b) (a := a) (show i < n by omega)
      (ha a List.mem_cons_self)
    simp only [fixedWeightSupportFrom]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · split_ifs <;> omega
      · have := hb x hx; omega
    · refine List.nodup_cons.2 ⟨?_, hnd⟩
      split_ifs with h
      · intro hi; have := hb i hi; omega
      · exact h
    · simp [hl]

/-- **HQC's fixed-weight sampler returns `w` distinct positions.** Let `n` and `b` be natural
numbers and `a_0, …, a_{w-1}` words with `w ≤ n` and every `a_i < 2^b`. Then the support
`fixedWeightSupport n b [a_0, …, a_{w-1}]` has `w` entries, all distinct and all less than `n`.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleSupport2 and
SampleFixedWeightVect, pp. 17–19)][gaborit2026hqc], which states the output support of a fixed
weight; the proof is derived here. -/
theorem fixedWeightSupport_spec {n b : ℕ} {as : List ℕ} (hw : as.length ≤ n)
    (ha : ∀ a ∈ as, a < 2 ^ b) :
    (fixedWeightSupport n b as).length = as.length ∧ (fixedWeightSupport n b as).Nodup ∧
      ∀ x ∈ fixedWeightSupport n b as, x < n := by
  obtain ⟨hb, hnd, hl⟩ := fixedWeightSupportFrom_spec n b as 0 (by omega) ha
  exact ⟨hl, hnd, fun x hx => (hb x hx).2⟩

/-- **HQC's fixed-weight vector has weight `w`.** Let `n` and `b` be natural numbers and
`a_0, …, a_{w-1}` words with `w ≤ n` and every `a_i < 2^b`. Then the vector
`fixedWeightVector n b [a_0, …, a_{w-1}]` in `F₂^n` has Hamming weight `w`.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1 (§3.3, SampleFixedWeightVect,
pp. 16–17)][gaborit2026hqc], which states that the output has weight `ω`; the proof is derived
here. -/
theorem hammingNorm_fixedWeightVector {n b : ℕ} {as : List ℕ} (hw : as.length ≤ n)
    (ha : ∀ a ∈ as, a < 2 ^ b) :
    hammingNorm (fixedWeightVector n b as) = as.length := by
  classical
  obtain ⟨hl, hnd, hlt⟩ := fixedWeightSupport_spec hw ha
  set S := fixedWeightSupport n b as
  have hfilter : (Finset.univ.filter fun k : Fin n => fixedWeightVector n b as k ≠ 0) =
      Finset.univ.filter fun k : Fin n => k.val ∈ S := by
    ext k
    simp [fixedWeightVector, S]
  have himage : (Finset.univ.filter fun k : Fin n => k.val ∈ S).map Fin.valEmbedding =
      S.toFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hx
      exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
  rw [hammingNorm, hfilter, ← Finset.card_map Fin.valEmbedding, himage,
    List.toFinset_card_of_nodup hnd, hl]

end Cslib.Crypto.HQC
