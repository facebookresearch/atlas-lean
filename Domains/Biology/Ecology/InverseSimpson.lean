/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverse Simpson index

A finite ecological community is represented by the relative abundances of its types: a vector
of nonnegative reals whose entries sum to one. The inverse Simpson index is the reciprocal of
the probability that two independent draws with replacement have the same type. It measures
effective diversity in units of types, rather than in units of probability or entropy.

## References

* E. H. Simpson, *Measurement of Diversity*, Nature **163** (1949), p. 688
  (concentration of type probabilities), [doi:10.1038/163688a0](https://doi.org/10.1038/163688a0).
* Human Microbiome Project Consortium, *Structure, function and diversity of the healthy human
  microbiome*, Nature **486** (2012), pp. 207–214, Figure 1A (within-subject alpha diversity
  measured by the **relative** inverse Simpson index, not the raw index defined here),
  [doi:10.1038/nature11234](https://doi.org/10.1038/nature11234).
-/

public section

open Convexity
open scoped BigOperators

namespace Domains.Biology.Ecology.InverseSimpson

variable {S : ℕ}

/-- **Inverse Simpson index.** For relative abundances `p` of `S` types, with each entry
nonnegative and total one, the index is `(∑ i, p.weights i ^ 2)⁻¹`. Absent types have abundance
zero and contribute zero; the simplex excludes `S = 0` and the sum of squares is positive.

See E. H. Simpson, *Measurement of Diversity*, p. 688, for the concentration. This definition
uses its raw reciprocal, not the relative inverse Simpson index reported by the Human Microbiome
Project Consortium in *Structure, function and diversity of the healthy human microbiome*,
Figure 1A. -/
noncomputable def inverseSimpson (p : StdSimplex ℝ (Fin S)) : ℝ :=
  (∑ i, p.weights i ^ 2)⁻¹

/-- **Evaluating the inverse Simpson index.** On the simplex of `S` types, the index is `d`
exactly when the sum of squared abundances is `d⁻¹`. -/
theorem inverseSimpson_eq_iff_sum_sq_eq_inv (p : StdSimplex ℝ (Fin S)) (d : ℝ) :
    inverseSimpson p = d ↔ (∑ i, p.weights i ^ 2) = d⁻¹ := by
  rw [inverseSimpson, inv_eq_iff_eq_inv]

private lemma exists_abundance_pos (p : StdSimplex ℝ (Fin S)) : ∃ i, 0 < p.weights i := by
  have h : 0 < ∑ i, p.weights i := p.total_of_fintype.symm ▸ zero_lt_one
  simpa using (Finset.sum_pos_iff_of_nonneg (fun i _ => p.weights_nonneg i)).mp h

private lemma concentration_pos (p : StdSimplex ℝ (Fin S)) : 0 < ∑ i, p.weights i ^ 2 := by
  obtain ⟨i, hi⟩ := exists_abundance_pos p
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => sq_nonneg (p.weights j))).2
    ⟨i, Finset.mem_univ _, pow_pos hi _⟩

private lemma concentration_le_one (p : StdSimplex ℝ (Fin S)) : (∑ i, p.weights i ^ 2) ≤ 1 := by
  simpa only [p.total_of_fintype, one_pow] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => p.weights_nonneg i)

private lemma card_types_pos (p : StdSimplex ℝ (Fin S)) : 0 < (S : ℝ) := by
  obtain ⟨i, _⟩ := exists_abundance_pos p
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

private lemma sum_centered_sq (p : StdSimplex ℝ (Fin S)) :
    (∑ i, (p.weights i - (S : ℝ)⁻¹) ^ 2) = (∑ i, p.weights i ^ 2) - (S : ℝ)⁻¹ := by
  let c : ℝ := (S : ℝ)⁻¹
  have hc : (S : ℝ) * c = 1 := mul_inv_cancel₀ (card_types_pos p).ne'
  have hc' : (S : ℝ) * c ^ 2 = c := by
    rw [pow_two, ← mul_assoc, hc, one_mul]
  calc
    (∑ i, (p.weights i - c) ^ 2) = ∑ i, (p.weights i ^ 2 - (2 * c) * p.weights i + c ^ 2) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (∑ i, p.weights i ^ 2) - c := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total_of_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc']
      ring

/-- **Bounds on inverse Simpson diversity.** For a community of `S` types with nonnegative
abundances summing to one, the index lies in the closed interval `[1, S]`. -/
theorem inverseSimpson_bounds (p : StdSimplex ℝ (Fin S)) :
    1 ≤ inverseSimpson p ∧ inverseSimpson p ≤ (S : ℝ) := by
  have hp := concentration_pos p
  constructor
  · simpa only [inverseSimpson, inv_one] using inv_anti₀ hp (concentration_le_one p)
  · have hvar : 0 ≤ ∑ i, (p.weights i - (S : ℝ)⁻¹) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmin := sub_nonneg.mp (sum_centered_sq p ▸ hvar)
    simpa only [inverseSimpson, inv_inv] using inv_anti₀ (inv_pos.mpr (card_types_pos p)) hmin

/-- **The upper equality case.** A community in the simplex on `S` types has inverse Simpson
index `S` exactly when all `S` abundances are `S⁻¹`. -/
theorem inverseSimpson_eq_card_iff (p : StdSimplex ℝ (Fin S)) :
    inverseSimpson p = (S : ℝ) ↔ ∀ i, p.weights i = (S : ℝ)⁻¹ := by
  rw [inverseSimpson_eq_iff_sum_sq_eq_inv, ← sub_eq_zero, ← sum_centered_sq,
    Finset.sum_sq_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, sub_eq_zero]

/-- **The lower equality case.** A community in the simplex on `S` types has inverse Simpson
index one exactly when some type has abundance one. -/
theorem inverseSimpson_eq_one_iff (p : StdSimplex ℝ (Fin S)) :
    inverseSimpson p = 1 ↔ ∃ i, p.weights i = 1 := by
  rw [inverseSimpson_eq_iff_sum_sq_eq_inv, inv_one]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_abundance_pos p
    have hterms : ∀ j ∈ (Finset.univ : Finset (Fin S)), 0 ≤ p.weights j - p.weights j ^ 2 := by
      intro j _
      have hj := p.weights_apply_le_one j
      nlinarith only [mul_nonneg (p.weights_nonneg j) (sub_nonneg.mpr hj)]
    have hsum : ∑ j, (p.weights j - p.weights j ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, p.total_of_fintype, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum i (Finset.mem_univ i)
    have hfactor : p.weights i * (1 - p.weights i) = 0 := by linarith only [hz]
    exact ⟨i, sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hi.ne') |>.symm⟩
  · rintro ⟨i, hi⟩
    have hle : p.weights i ^ 2 ≤ ∑ j, p.weights j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (p.weights j)) (Finset.mem_univ i)
    rw [hi, one_pow] at hle
    exact le_antisymm (concentration_le_one p) hle

/-- **Diversity of an equally abundant support.** If the abundances are `1 / #s` on a nonempty
set `s` of types and zero off `s`, the inverse Simpson index is `#s`. The ambient simplex may
contain additional zero-abundance types. -/
theorem inverseSimpson_eq_card_of_uniform_support (p : StdSimplex ℝ (Fin S))
    (s : Finset (Fin S)) (hs : s.Nonempty)
    (hp : ∀ i, p.weights i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) :
    inverseSimpson p = (s.card : ℝ) := by
  rw [inverseSimpson_eq_iff_sum_sq_eq_inv]
  have hcard : (s.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hs.card_pos)
  calc
    (∑ i, p.weights i ^ 2) = ∑ i ∈ s, p.weights i ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp [hp i, hi]
    _ = ∑ _i ∈ s, ((s.card : ℝ)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hp, ite_eq_left hi]
    _ = (s.card : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- **Order-two Hill number.** For relative abundances in the simplex on `S` types, the
order-`q` expression `(∑ i, pᵢ ^ q) ^ (1 / (1 - q))` at `q = 2` gives the inverse Simpson
index. Both powers in this expression are real powers. -/
theorem inverseSimpson_eq_hill_two (p : StdSimplex ℝ (Fin S)) :
    inverseSimpson p = (∑ i, p.weights i ^ (2 : ℝ)) ^ (1 / (1 - (2 : ℝ))) := by
  rw [show (1 / (1 - (2 : ℝ))) = -1 by norm_num, Real.rpow_neg_one]
  simp only [inverseSimpson, Real.rpow_two]

/-- **Probability of a same-type pair.** For two independent draws with replacement from
relative abundances in the simplex on `S` types, a pair `(i, j)` has probability `pᵢ * pⱼ`.
Summing these probabilities over the diagonal gives the reciprocal of the inverse Simpson index. -/
theorem inv_inverseSimpson_eq_same_type_probability (p : StdSimplex ℝ (Fin S)) :
    (inverseSimpson p)⁻¹ = ∑ i, ∑ j, if j = i then p.weights i * p.weights j else 0 := by
  rw [inverseSimpson, inv_inv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-- **Abundance transfer to a commoner type.** For communities `p` and `q` in the simplex on
`S` types, suppose `q` transfers `t > 0` from type `i` to a distinct type `j`, leaving the other
abundances unchanged. If `pᵢ ≤ pⱼ`, the inverse Simpson index of `q` is strictly smaller.
The simplex condition on `q` ensures the transfer does not make the donor abundance negative. -/
theorem inverseSimpson_lt_of_transfer {p q : StdSimplex ℝ (Fin S)} {i j : Fin S} {t : ℝ}
    (hij : i ≠ j) (ht : 0 < t) (hle : p.weights i ≤ p.weights j)
    (hi : q.weights i = p.weights i - t) (hj : q.weights j = p.weights j + t)
    (hrest : ∀ k, k ≠ i → k ≠ j → q.weights k = p.weights k) :
    inverseSimpson q < inverseSimpson p := by
  rw [inverseSimpson, inverseSimpson, inv_lt_inv₀ (concentration_pos q) (concentration_pos p)]
  have hsplit (f : Fin S → ℝ) :
      (∑ k, f k) = (∑ k ∈ (Finset.univ.erase i).erase j, f k) + f j + f i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [hsplit (fun k => p.weights k ^ 2), hsplit (fun k => q.weights k ^ 2), hi, hj]
  have hsame : (∑ k ∈ (Finset.univ.erase i).erase j, q.weights k ^ 2) =
      ∑ k ∈ (Finset.univ.erase i).erase j, p.weights k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  rw [hsame]
  nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hle), mul_pos ht ht]

/-- **Schur concavity of the inverse Simpson index.** For two relative abundance vectors `p`
and `q` on `S` types, order their coordinates from largest to smallest via permutations `ep`
and `eq`. If each prefix sum for `q` is at least the corresponding prefix sum for `p`
(so `q` majorizes `p`), then the index of `q` is at most the index of `p`. Both vectors
have total one because they belong to the simplex. -/
theorem inverseSimpson_le_of_majorizes {p q : StdSimplex ℝ (Fin S)}
    (ep eq : Equiv.Perm (Fin S))
    (hp : Antitone fun i => p.weights (ep i)) (hq : Antitone fun i => q.weights (eq i))
    (hprefix : ∀ k (hk : k ≤ S),
      (∑ i : Fin k, p.weights (ep (Fin.castLE hk i))) ≤
        ∑ i : Fin k, q.weights (eq (Fin.castLE hk i))) :
    inverseSimpson q ≤ inverseSimpson p := by
  rw [inverseSimpson, inverseSimpson, inv_le_inv₀ (concentration_pos q) (concentration_pos p)]
  -- Extend the sorted weights by zero so we can use summation by parts on natural indices.
  let P (i : ℕ) : ℝ := if hi : i < S then p.weights (ep ⟨i, hi⟩) else 0
  let Q (i : ℕ) : ℝ := if hi : i < S then q.weights (eq ⟨i, hi⟩) else 0
  have hP (k : ℕ) (hk : k ≤ S) :
      (∑ i ∈ Finset.range k, P i) = ∑ i : Fin k, p.weights (ep (Fin.castLE hk i)) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [P, dite_eq_left hi', dite_eq_left (hi'.trans_le hk), Fin.castLE_mk]
  have hQ (k : ℕ) (hk : k ≤ S) :
      (∑ i ∈ Finset.range k, Q i) = ∑ i : Fin k, q.weights (eq (Fin.castLE hk i)) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [Q, dite_eq_left hi', dite_eq_left (hi'.trans_le hk), Fin.castLE_mk]
  have htotal : ∑ i ∈ Finset.range S, (Q i - P i) = 0 := by
    rw [Finset.sum_sub_distrib, hQ S le_rfl, hP S le_rfl]
    simp only [Fin.castLE_refl, Equiv.sum_comp eq (fun i => q.weights i),
      Equiv.sum_comp ep (fun i => p.weights i), p.total_of_fintype, q.total_of_fintype, sub_self]
  have hdiff : 0 ≤ ∑ i ∈ Finset.range S, (Q i + P i) • (Q i - P i) := by
    rw [Finset.sum_range_by_parts (fun i => Q i + P i) (fun i => Q i - P i), htotal, smul_zero]
    apply sub_nonneg.mpr
    refine Finset.sum_nonpos fun i hi => ?_
    have hi' : i + 1 < S := by have := Finset.mem_range.mp hi; omega
    have hiS : i < S := by omega
    have hle : Q (i + 1) + P (i + 1) ≤ Q i + P i := by
      simpa only [Q, P, dite_eq_left hi', dite_eq_left hiS] using
        add_le_add (hq (show (⟨i, hiS⟩ : Fin S) ≤ ⟨i + 1, hi'⟩ from Nat.le_succ i))
          (hp (show (⟨i, hiS⟩ : Fin S) ≤ ⟨i + 1, hi'⟩ from Nat.le_succ i))
    have hn : 0 ≤ ∑ j ∈ Finset.range (i + 1), (Q j - P j) := by
      rw [Finset.sum_sub_distrib, hQ _ hi'.le, hP _ hi'.le]
      exact sub_nonneg.mpr (hprefix _ hi'.le)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hn
  have hsquares : 0 ≤ (∑ i ∈ Finset.range S, Q i ^ 2) - ∑ i ∈ Finset.range S, P i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    convert hdiff using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    ring
  rw [← Fin.sum_univ_eq_sum_range (fun i => Q i ^ 2) S,
    ← Fin.sum_univ_eq_sum_range (fun i => P i ^ 2) S] at hsquares
  have heqP := Equiv.sum_comp ep (fun i => p.weights i ^ 2)
  have heqQ := Equiv.sum_comp eq (fun i => q.weights i ^ 2)
  simpa only [P, Q, dite_eq_left (Fin.isLt _), heqP, heqQ] using sub_nonneg.mp hsquares

end Domains.Biology.Ecology.InverseSimpson
