/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyReisner.HochsterLocalization
public import MathlibExt.Combinatorics.StanleyReisner.HochsterComplex

/-!
# Vanishing of the Čech cohomology of a Cohen–Macaulay face ring below its dimension

Let `K` be a finite simplicial complex on `ℕ` that satisfies Reisner's link condition over `ℚ`
and is pure with facets of `d` elements. We show that the Čech cohomology of the face ring
`ℚ[K]` on its variables vanishes in every degree `i < d`
(`MathlibExt.Combinatorics.StanleyReisner.isCechAcyclicAt_faceRing`).

Write a Čech cocycle with common denominators, `c_S = p_S / x_S^t`. For every integer vector `a`
the Laurent coefficients of `c` at `a` form a cocycle of the combinatorial complex of
`Δ(F, H) = {S | F ⊆ S, S ∪ H ∈ K}`, where `F` and `H` are the sets where `a` is negative and
positive. These complexes are acyclic below `d` (`exists_cechCoboundary`), and only finitely many
`a` occur, so the combinatorial coboundaries assemble into a Čech cochain whose differential is
`c`. This is the part of Hochster's computation of the local cohomology of a face ring that is
needed for Reisner's criterion.

## References

* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics 41,
  Birkhäuser, 1996, Chapter II.
* W. Bruns, J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Stud. Adv. Math. 39,
  Cambridge University Press, 1998, Chapter 5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.StanleyReisner

open MvPolynomial LocalizedModule
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.CohenMacaulayPartitionabilityAMR156Problem0005Wanted
open MathlibExt.RingTheory.CechComplex

section Vanishing

variable {K : Finset (Finset ℕ)}

/-- The set of vertices at which an integer vector is negative, as a subset of `ℕ`. -/
def negN (a : vertexSet K → ℤ) : Finset ℕ :=
  (Finset.univ.filter fun v => a v < 0).map (Function.Embedding.subtype _)

/-- The set of vertices at which an integer vector is positive, as a subset of `ℕ`. -/
def posN (a : vertexSet K → ℤ) : Finset ℕ :=
  (Finset.univ.filter fun v => 0 < a v).map (Function.Embedding.subtype _)

/-- Membership in the negative support of an integer vector. -/
theorem mem_negN {a : vertexSet K → ℤ} {n : ℕ} :
    n ∈ negN a ↔ ∃ h : n ∈ vertexSet K, a ⟨n, h⟩ < 0 := by
  simp [negN]

/-- Membership in the positive support of an integer vector. -/
theorem mem_posN {a : vertexSet K → ℤ} {n : ℕ} :
    n ∈ posN a ↔ ∃ h : n ∈ vertexSet K, 0 < a ⟨n, h⟩ := by
  simp [posN]

/-- The negative and positive supports of an integer vector are disjoint. -/
theorem disjoint_negN_posN (a : vertexSet K → ℤ) : Disjoint (negN a) (posN a) := by
  rw [Finset.disjoint_left]
  intro n hn hp
  obtain ⟨h, h1⟩ := mem_negN.mp hn
  obtain ⟨h', h2⟩ := mem_posN.mp hp
  omega

/-- If the negative support of `a` lies in `S`, then `supp a ∪ S ⊆ S ∪ pos a`. -/
theorem suppN_union_subset {a : vertexSet K → ℤ} {S : Finset ℕ} (hS : negN a ⊆ S) :
    suppN a ∪ S ⊆ S ∪ posN a := by
  intro n hn
  rcases Finset.mem_union.mp hn with hn | hn
  · obtain ⟨h, ha⟩ := mem_suppN.mp hn
    rcases lt_or_gt_of_ne ha with hlt | hlt
    · exact Finset.mem_union_left _ (hS (mem_negN.mpr ⟨h, hlt⟩))
    · exact Finset.mem_union_right _ (mem_posN.mpr ⟨h, hlt⟩)
  · exact Finset.mem_union_left _ hn

/-- `S ∪ pos a ⊆ supp a ∪ S`. -/
theorem union_posN_subset (a : vertexSet K → ℤ) (S : Finset ℕ) :
    S ∪ posN a ⊆ suppN a ∪ S := by
  intro n hn
  rcases Finset.mem_union.mp hn with hn | hn
  · exact Finset.mem_union_right _ hn
  · obtain ⟨h, ha⟩ := mem_posN.mp hn
    exact Finset.mem_union_left _ (mem_suppN.mpr ⟨h, ha.ne'⟩)

/-- If `a` is negative at a vertex outside `S`, the Laurent coefficient at `a + t 1_S` vanishes. -/
theorem laurentCoeff_eq_zero_of_mem_negN {a : vertexSet K → ℤ} {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ negN a) (hnS : n ∉ S) (t : ℕ) (P : MvPolynomial (vertexSet K) ℚ) :
    laurentCoeff (a + (t : ℤ) • indZ K S) P = 0 := by
  obtain ⟨h, ha⟩ := mem_negN.mp hn
  refine laurentCoeff_of_not_nonneg (fun h0 => ?_) P
  have := h0 ⟨n, h⟩
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, indZ, hnS, ite_false, smul_zero,
    add_zero] at this
  omega

/-- Laurent coefficients are linear over integer scalars. -/
theorem laurentCoeff_intCast_mul (A : vertexSet K → ℤ) (z : ℤ) (P : MvPolynomial (vertexSet K) ℚ) :
    laurentCoeff A ((z : MvPolynomial (vertexSet K) ℚ) * P) = (z : ℚ) * laurentCoeff A P := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (vertexSet K) ℚ), laurentCoeff_C_mul]

/-- Multiplying by `x_v^t`, for `v ∈ T`, shifts Laurent coefficients from `a + t 1_{T \ {v}}` to
`a + t 1_T`. -/
theorem laurentCoeff_vertexVar_pow_mul {T : Finset ℕ} {v : ℕ} (hv : v ∈ T) (hT : T ⊆ vertexSet K)
    (a : vertexSet K → ℤ) (t : ℕ) (P : MvPolynomial (vertexSet K) ℚ) :
    laurentCoeff (a + (t : ℤ) • indZ K T) (vertexVar K v ^ t * P) =
      laurentCoeff (a + (t : ℤ) • indZ K (T.erase v)) P := by
  classical
  have hvV := hT hv
  have hidx : a + (t : ℤ) • indZ K T =
      (a + (t : ℤ) • indZ K (T.erase v)) +
        fun w => ((Finsupp.single (⟨v, hvV⟩ : vertexSet K) t) w : ℤ) := by
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, indZ, smul_eq_mul, Finsupp.single_apply,
      Finset.mem_erase]
    by_cases hw : w.1 = v
    · have : (⟨v, hvV⟩ : vertexSet K) = w := Subtype.ext hw.symm
      simp [this, hw, hv]
    · have : (⟨v, hvV⟩ : vertexSet K) ≠ w := fun e => hw (congrArg Subtype.val e).symm
      simp [this, hw]
  rw [hidx, vertexVar, dite_eq_left hvV, X_pow_eq_monomial, laurentCoeff_monomial_mul]

/-- **Hochster-type vanishing.** Let `K` be a finite simplicial complex on `ℕ` that is
Cohen–Macaulay over `ℚ` (Reisner's link condition) and pure with all facets of `d` elements.
Then the Čech cohomology of the face ring `ℚ[K]`, on the variables `x_n` (`n` a vertex of `K`,
and `x_n = 0` for the other `n ∈ ℕ`), vanishes in every degree `i < d`. -/
theorem isCechAcyclicAt_faceRing (hK : IsSimplicialComplex K) (hCM : IsCohenMacaulayOverRat K)
    {d : ℕ} (hpure : ∀ F, IsFacet K F → F.card = d) {i : ℕ} (hi : i < d) :
    IsCechAcyclicAt (vertexVar K) (faceRing ℚ K) i := by
  classical
  intro c hc hdc
  -- common representatives `c S = p S / x_S^t`
  obtain ⟨t, ht⟩ := exists_common_faceRingFrac c (vertexSet K).powerset
  choose! p₀ hp₀ using ht
  let p : Finset ℕ → MvPolynomial (vertexSet K) ℚ := fun S => if S.card = i then p₀ S else 0
  have hp : ∀ S ⊆ vertexSet K, c S = faceRingFrac S (p S) t := by
    intro S hS
    simp only [p]
    split_ifs with h
    · exact hp₀ S (Finset.mem_powerset.mpr hS)
    · rw [hc S h, faceRingFrac_zero]
  have hpi : ∀ S, S.card ≠ i → p S = 0 := fun S h => by simp [p, h]
  -- the cocycle condition on Laurent coefficients
  have hcoc0 : ∀ T ⊆ vertexSet K, ∀ a : vertexSet K → ℤ, suppN a ∪ T ∈ K →
      ∑ v ∈ T, (sign v T : ℚ) * laurentCoeff (a + (t : ℤ) • indZ K (T.erase v)) (p (T.erase v)) =
        0 := by
    intro T hT a ha
    have h := congrFun hdc T
    rw [d_faceRingFrac hp hT, Pi.zero_apply, ← faceRingFrac_zero T 0,
      faceRingFrac_eq_faceRingFrac_iff hK hT] at h
    have := h a ha
    rw [laurentCoeff_zero, laurentCoeff_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [laurentCoeff_intCast_mul, laurentCoeff_vertexVar_pow_mul hv hT]
  -- the combinatorial cocycles, one for each multidegree
  let φ : (vertexSet K → ℤ) → Finset ℕ → ℚ := fun a S =>
    if negN a ⊆ S ∧ S ∪ posN a ∈ K then laurentCoeff (a + (t : ℤ) • indZ K S) (p S) else 0
  have hφ : ∀ a S, φ a S ≠ 0 → (negN a ⊆ S ∧ S ∪ posN a ∈ K) ∧ S.card = i := by
    intro a S hS
    simp only [φ] at hS
    split_ifs at hS with hcond
    · refine ⟨hcond, ?_⟩
      by_contra hne
      rw [hpi S hne, laurentCoeff_zero] at hS
      exact hS rfl
    · exact absurd rfl hS
  have hφcoc : ∀ a T, negN a ⊆ T → T ∪ posN a ∈ K →
      ∑ v ∈ T, (sign v T : ℚ) * φ a (T.erase v) = 0 := by
    intro a T hneg hTK
    have hT : T ⊆ vertexSet K :=
      (Finset.subset_union_left).trans (subset_vertexSet hTK)
    rw [← hcoc0 T hT a (hK _ hTK _ (suppN_union_subset hneg))]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    simp only [φ]
    split_ifs with hcond
    · rfl
    · have hsub : (T.erase v) ∪ posN a ∈ K :=
        hK _ hTK _ (Finset.union_subset_union (Finset.erase_subset _ _) subset_rfl)
      have : ¬ negN a ⊆ T.erase v := fun h => hcond ⟨h, hsub⟩
      obtain ⟨n, hn, hnT⟩ := Finset.not_subset.mp this
      exact (laurentCoeff_eq_zero_of_mem_negN hn hnT t _).symm
  choose g hgsupp hg using fun a =>
    exists_cechCoboundary hK hCM hpure (disjoint_negN_posN a) hi (φ a) (hφ a) (hφcoc a)
  -- the finitely many multidegrees that occur
  let A : Finset (vertexSet K → ℤ) := (vertexSet K).powerset.biUnion fun S =>
    (p S).support.image fun b => (fun v => (b v : ℤ)) - (t : ℤ) • indZ K S
  have hA_lb : ∀ a ∈ A, ∀ v, -(t : ℤ) ≤ a v := by
    intro a ha v
    simp only [A, Finset.mem_biUnion, Finset.mem_image] at ha
    obtain ⟨S, -, b, -, rfl⟩ := ha
    simp only [Pi.sub_apply, Pi.smul_apply, indZ, smul_eq_mul]
    split_ifs <;> omega
  have hA_mem : ∀ S ⊆ vertexSet K, ∀ a,
      laurentCoeff (a + (t : ℤ) • indZ K S) (p S) ≠ 0 → a ∈ A := by
    intro S hS a ha
    unfold laurentCoeff at ha
    split_ifs at ha with h0
    · simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      refine ⟨S, hS, _, mem_support_iff.mpr ha, ?_⟩
      funext v
      have := h0 v
      simp only [Pi.zero_apply, Pi.add_apply] at this
      simp only [toNatExp_apply, Pi.sub_apply, Pi.add_apply]
      omega
    · exact absurd rfl ha
  -- the coboundary
  let q : Finset ℕ → MvPolynomial (vertexSet K) ℚ := fun S =>
    ∑ a ∈ A, C (g a S) * monomial (toNatExp (a + (t : ℤ) • indZ K S)) 1
  have hq : ∀ S a',
      laurentCoeff (a' + (t : ℤ) • indZ K S) (q S) = if a' ∈ A then g a' S else 0 := by
    intro S a'
    simp only [q, laurentCoeff_sum, laurentCoeff_C_mul, laurentCoeff_monomial]
    rw [← Finset.sum_ite_eq' A a' (fun a => g a S)]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hg0 : g a S = 0
    · simp [hg0]
    · have hneg := (hgsupp a S hg0).1.1
      have hnn : 0 ≤ a + (t : ℤ) • indZ K S := by
        intro v
        simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, indZ, smul_eq_mul]
        split_ifs with hv
        · have := hA_lb a ha v; omega
        · by_contra hlt
          have hlt' : a v < 0 := by omega
          exact hv (hneg (mem_negN.mpr ⟨v.2, hlt'⟩))
      have hcast : (fun v => ((toNatExp (a + (t : ℤ) • indZ K S)) v : ℤ)) =
          a + (t : ℤ) • indZ K S := by
        funext v
        have := hnn v
        simp only [Pi.zero_apply] at this
        simp only [toNatExp_apply]
        omega
      rw [hcast]
      by_cases haa : a = a'
      · simp [haa]
      · have : a' + (t : ℤ) • indZ K S ≠ a + (t : ℤ) • indZ K S := fun e =>
          haa (add_right_cancel e).symm
        rw [ite_eq_right this, ite_eq_right haa, mul_zero]
  let b : Cochain (vertexVar K) (faceRing ℚ K) := fun S =>
    if S ⊆ vertexSet K then faceRingFrac S (q S) t else 0
  have hb : ∀ S ⊆ vertexSet K, b S = faceRingFrac S (q S) t := fun S hS => by simp [b, hS]
  refine ⟨b, fun S hS => ?_, ?_⟩
  · simp only [b]
    split_ifs with hSV
    · have hq0 : q S = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hg0 : g a S = 0
        · simp [hg0]
        · exact absurd (hgsupp a S hg0).2 hS
      rw [hq0, faceRingFrac_zero]
    · rfl
  · funext T
    by_cases hT : T ⊆ vertexSet K
    swap
    · have := subsingleton_of_not_subset (K := K) hT
      exact Subsingleton.elim _ _
    rw [d_faceRingFrac hb hT, hp T hT, faceRingFrac_eq_faceRingFrac_iff hK hT]
    intro a' ha'
    rw [laurentCoeff_sum]
    have hterm : ∀ v ∈ T, laurentCoeff (a' + (t : ℤ) • indZ K T)
        ((sign v T : MvPolynomial (vertexSet K) ℚ) * (vertexVar K v ^ t * q (T.erase v))) =
          (sign v T : ℚ) * (if a' ∈ A then g a' (T.erase v) else 0) := by
      intro v hv
      rw [laurentCoeff_intCast_mul, laurentCoeff_vertexVar_pow_mul hv hT, hq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hA : a' ∈ A
    · simp only [hA, ite_true]
      by_cases hneg : negN a' ⊆ T
      · have hTK : T ∪ posN a' ∈ K := hK _ ha' _ (union_posN_subset a' T)
        rw [hg a' T hneg hTK]
        simp [φ, hneg, hTK]
      · obtain ⟨n, hn, hnT⟩ := Finset.not_subset.mp hneg
        rw [laurentCoeff_eq_zero_of_mem_negN hn hnT t]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hg0 : g a' (T.erase v) = 0
        · rw [hg0, mul_zero]
        · exact absurd ((hgsupp a' _ hg0).1.1 hn) (fun h => hnT (Finset.mem_of_mem_erase h))
    · simp only [hA, ite_false, mul_zero, Finset.sum_const_zero]
      by_contra hne
      exact hA (hA_mem T hT a' (Ne.symm hne))

end Vanishing

end MathlibExt.Combinatorics.StanleyReisner
