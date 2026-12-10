/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SignCriterionToricSteadyStates
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the sign criterion for multistationarity -/

namespace DomainsTest.Biology.SignCriterionToricSteadyStates

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.ToricSteadyStatesWanted
open WantedExt.Biology.ElementaryModesWanted
open WantedExt.Biology.SignCriterionToricSteadyStatesWanted

/-- The reversible pair `X → Y`, `Y → X` on two species. -/
private def testSrc : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]

private def testProd : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]

private def testG : ReactionNetwork (Fin 2) (Fin 2) := ⟨testSrc, testProd⟩

private def testPart : Fin 2 → Fin 1 := fun _ => 0

private def testA : Matrix (Fin 1) (Fin 2) ℤ := fun _ i => ![1, 1] i

private def testZ : Matrix (Fin 2) (Fin 1) ℤ := fun i _ => ![1, -1] i

private def testM : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => ![1, 1] i

private theorem testInj : Function.Injective testSrc := by decide

private theorem testComplexes : Set.range testSrc = testG.complexes := by
  ext z
  simp only [ReactionNetwork.complexes, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact Or.inl ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j, rfl⟩
    · fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩

private theorem pairH31 {s : ℕ} (y : Fin 2 → Fin s → ℕ)
    (G : ReactionNetwork (Fin s) (Fin 2)) (hsrc : G.src = y)
    (hprod : G.prod = ![y 1, y 0]) (i0 : Fin s)
    (hdiff : (y 0 i0 : ℝ) - y 1 i0 = 1) :
    ∀ k : Fin 2 → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin 1) ℝ
        (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b testPart := by
  intro k hk
  have hy : y 0 ≠ y 1 := by
    intro h
    have heq := congrFun h i0
    rw [heq, sub_self] at hdiff
    exact zero_ne_one hdiff
  have hκ00 : complexPairRates G y k 0 0 = 0 := by
    simp [complexPairRates, hsrc, hprod, Fin.sum_univ_two, Ne.symm hy]
  have hκ01 : complexPairRates G y k 0 1 = k 0 := by
    simp [complexPairRates, hsrc, hprod, Fin.sum_univ_two, hy, Ne.symm hy]
  have hκ10 : complexPairRates G y k 1 0 = k 1 := by
    simp [complexPairRates, hsrc, hprod, Fin.sum_univ_two, hy, Ne.symm hy]
  have hκ11 : complexPairRates G y k 1 1 = 0 := by
    simp [complexPairRates, hsrc, hprod, Fin.sum_univ_two, hy]
  have hSig : ∀ w : Fin 2 → ℝ, ∀ s : Fin s,
      sigmaMap y (complexPairRates G y k) w s =
        (k 1 * w 1 - k 0 * w 0) * ((y 0 s : ℝ) - y 1 s) := by
    intro w s
    rw [sigmaMap_apply]
    simp only [Fin.sum_univ_two, hκ00, hκ01, hκ10, hκ11]
    ring
  have hker_eq : ∀ w : Fin 2 → ℝ,
      w ∈ LinearMap.ker (sigmaMap y (complexPairRates G y k)) ↔
        k 0 * w 0 = k 1 * w 1 := by
    intro w
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have h0 := congrFun h i0
      rw [hSig, hdiff, mul_one, Pi.zero_apply] at h0
      linarith
    · intro h
      funext s
      rw [hSig]
      have hfac : k 1 * w 1 - k 0 * w 0 = 0 := by linarith
      rw [hfac, zero_mul, Pi.zero_apply]
  have hker_mem : ![k 1, k 0] ∈
      LinearMap.ker (sigmaMap y (complexPairRates G y k)) := by
    rw [hker_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let bv : ↥(LinearMap.ker (sigmaMap y (complexPairRates G y k))) :=
    ⟨![k 1, k 0], hker_mem⟩
  refine ⟨Module.Basis.mk (v := fun _ => bv) ?hli ?hsp, ?h31⟩
  · rw [linearIndependent_unique_iff]
    intro h
    have h1 := congrFun (congrArg Subtype.val h) 0
    rw [Submodule.coe_zero, Pi.zero_apply] at h1
    change (k 1 : ℝ) = 0 at h1
    exact (hk 1).ne' h1
  · intro z _
    have hkerz := (hker_eq _).mp z.2
    have hk1 : k 1 ≠ 0 := (hk 1).ne'
    have hmem0 : (fun _ : Fin 1 => bv) 0 ∈
        Submodule.span ℝ (Set.range (fun _ : Fin 1 => bv)) :=
      Submodule.subset_span (Set.mem_range_self 0)
    have hzs : z = (z.val 0 / k 1) • (fun _ : Fin 1 => bv) 0 := by
      apply Subtype.ext
      funext s
      fin_cases s
      · rw [Submodule.coe_smul]
        change z.val 0 = (z.val 0 / k 1) * ![k 1, k 0] 0
        rw [Matrix.cons_val_zero, div_mul_cancel₀ _ hk1]
      · rw [Submodule.coe_smul]
        change z.val 1 = (z.val 0 / k 1) * ![k 1, k 0] 1
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, div_mul_eq_mul_div, eq_div_iff hk1,
          mul_comm (z.val 1), mul_comm (z.val 0)]
        exact hkerz.symm
    rw [hzs]
    exact Submodule.smul_mem _ _ hmem0
  · intro i c
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [Module.Basis.mk_apply]
    fin_cases c
    · change (k 1 : ℝ) ≠ 0 ↔ testPart 0 = 0
      exact iff_of_true (hk 1).ne' rfl
    · change (k 0 : ℝ) ≠ 0 ↔ testPart 1 = 0
      exact iff_of_true (hk 0).ne' rfl

private theorem testH31 : ∀ k : Fin 2 → ℝ, (∀ j, 0 < k j) →
    ∃ b : Module.Basis (Fin 1) ℝ
      (LinearMap.ker (sigmaMap testSrc (complexPairRates testG testSrc k))),
      Condition31 testSrc (complexPairRates testG testSrc k) b testPart :=
  pairH31 testSrc testG rfl rfl 0 (by norm_num [testSrc])

private theorem testHA : LinearIndependent ℝ fun j i => ((testA j i : ℤ) : ℝ) := by
  rw [linearIndependent_unique_iff]
  intro h
  have h0 := congrFun h 0
  simp only [testA, Matrix.cons_val_zero, Int.cast_one, Pi.zero_apply] at h0
  exact one_ne_zero h0

private theorem testHker : ∀ v : Fin 2 → ℝ, (∀ j, ∑ i, ((testA j i : ℤ) : ℝ) * v i = 0) ↔
    v ∈ Submodule.span ℝ {u | ∃ c c', testPart c = testPart c' ∧
      u = fun i => (testSrc c' i : ℝ) - testSrc c i} := by
  intro v
  constructor
  · intro h
    have h0 := h 0
    rw [Fin.sum_univ_two] at h0
    norm_num [testA] at h0
    have hu : (fun i => (testSrc 0 i : ℝ) - testSrc 1 i) ∈
        Submodule.span ℝ {u | ∃ c c', testPart c = testPart c' ∧
          u = fun i => (testSrc c' i : ℝ) - testSrc c i} :=
      Submodule.subset_span ⟨1, 0, rfl, rfl⟩
    have hveq : v = v 0 • (fun i => (testSrc 0 i : ℝ) - testSrc 1 i) := by
      funext i
      fin_cases i
      · change v 0 = v 0 * ((testSrc 0 0 : ℝ) - testSrc 1 0)
        norm_num [testSrc]
      · change v 1 = v 0 * ((testSrc 0 1 : ℝ) - testSrc 1 1)
        norm_num [testSrc]
        linarith [h0]
    rw [hveq]
    exact Submodule.smul_mem _ _ hu
  · intro hmem j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    refine Submodule.span_induction
      (p := fun z _ => ∑ i, ((testA 0 i : ℤ) : ℝ) * z i = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨c, c', -, rfl⟩
      rw [Fin.sum_univ_two]
      fin_cases c <;> fin_cases c' <;> norm_num [testA, testSrc]
    · simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    · intro z1 z2 _ _ ih1 ih2
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
    · intro r z _ ih
      simp only [Pi.smul_apply, smul_eq_mul]
      have hfactor : ∀ i, ((testA 0 i : ℤ) : ℝ) * (r * z i) =
          r * (((testA 0 i : ℤ) : ℝ) * z i) := fun i => by ring
      simp only [hfactor, ← Finset.mul_sum, ih, mul_zero]

private theorem testHq : 0 < 1 := one_pos

private theorem testHflux : ∀ j : Fin 2,
    ∃ v ∈ fluxCone (stoichiometricMatrix testG) Set.univ, v j ≠ 0 := by
  intro j
  refine ⟨![1, 1], ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · funext s
      have hsrc : ∀ j, testG.src j = testSrc j := fun j => rfl
      have hprod : ∀ j, testG.prod j = testProd j := fun j => rfl
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometricMatrix, hsrc,
        hprod, Pi.zero_apply]
      fin_cases s <;> norm_num [testSrc, testProd]
    · intro i _
      fin_cases i <;> norm_num
  · fin_cases j <;> norm_num

private theorem testHgen : ∀ v : Fin 2 → ℝ,
    v ∈ fluxCone (stoichiometricMatrix testG) Set.univ ↔
      ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ testM.mulVec lam = v := by
  intro v
  have hsrc : ∀ j, testG.src j = testSrc j := fun j => rfl
  have hprod : ∀ j, testG.prod j = testProd j := fun j => rfl
  constructor
  · intro hmem
    have hN := hmem.1
    have hpos := hmem.2
    have h01 : v 0 = v 1 := by
      have h0 := congrFun hN 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometricMatrix, hsrc,
        hprod, Pi.zero_apply] at h0
      norm_num [testSrc, testProd] at h0
      linarith
    refine ⟨fun _ => v 0, fun _ => hpos 0 (Set.mem_univ 0), ?_⟩
    funext j
    fin_cases j
    · change testM.mulVec (fun _ => v 0) 0 = v 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, testM, Matrix.cons_val_zero]
      ring
    · change testM.mulVec (fun _ => v 0) 1 = v 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, testM, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [one_mul]
      exact h01
  · rintro ⟨lam, hlam, rfl⟩
    have hMlam : ∀ j, testM.mulVec lam j = lam 0 := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, testM]
      fin_cases j <;> simp
    refine ⟨?_, ?_⟩
    · funext s
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometricMatrix, hsrc,
        hprod, Pi.zero_apply, testM]
      fin_cases s <;> norm_num [testSrc, testProd]
    · intro j _
      rw [hMlam j]
      exact hlam 0

private theorem test_sign : IsSignWitness testA testZ ![1, 1] ![1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [Matrix.cons_val_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  · intro h
    have h0 := congrFun h 0
    rw [Matrix.cons_val_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  · refine ⟨fun _ => (1 : ℝ), ?_⟩
    funext i
    have hLHS : ∀ i, (Matrix.mulVecLin (fun i j => ((testA j i : ℤ) : ℝ)) (fun _ => (1 : ℝ))) i =
        ∑ j, ((testA j i : ℤ) : ℝ) * 1 := fun i => rfl
    fin_cases i
    · rw [hLHS, Fin.sum_univ_one]
      norm_num [testA]
    · rw [hLHS, Fin.sum_univ_one]
      norm_num [testA]
  · rw [LinearMap.mem_ker]
    funext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hLHS : (Matrix.mulVecLin (fun j i => ((testZ i j : ℤ) : ℝ)) ![1, 1]) 0 =
        ∑ i, ((testZ i 0 : ℤ) : ℝ) * ![1, 1] i := rfl
    rw [hLHS, Fin.sum_univ_two]
    norm_num [testZ]
  · intro i
    rfl

private theorem test_iff :
    (∃ k x₁ x₂, IsMultistationarityWitness testG testZ k x₁ x₂) ↔
      ∃ α σ, IsSignWitness testA testZ α σ :=
  (exists_multistationarity_iff_sign_witness testG testSrc testInj testComplexes testPart
    testH31 testA testHA testHker testZ testHq testHflux).1

private theorem test_part2 :
    (∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < testM.mulVec lam j)) ∧
      (∀ α σ : Fin 2 → ℝ, IsSignWitness testA testZ α σ →
        ∀ a : Fin 2 → ℝ, (∀ i, α i = 0 → 0 < a i) →
        ∀ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) → (∀ j, 0 < testM.mulVec lam j) →
          let x₁ := firstState α σ a
          let x₂ := fun i => x₁ i * Real.exp (α i)
          let k := fun j => testM.mulVec lam j / (∏ i, x₁ i ^ testG.src j i)
          IsMultistationarityWitness testG testZ k x₁ x₂ ∧ x₂ - x₁ = σ ∧
            ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i) ∧
      (∀ (k : Fin 2 → ℝ) (x₁ x₂ : Fin 2 → ℝ),
          IsMultistationarityWitness testG testZ k x₁ x₂ →
          let α := fun i => Real.log (x₂ i) - Real.log (x₁ i)
          let σ := x₂ - x₁
          IsSignWitness testA testZ α σ ∧
            ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < testM.mulVec lam j) ∧
              x₁ = firstState α σ x₁ ∧
              x₂ = (fun i => x₁ i * Real.exp (α i)) ∧
              k = (fun j => testM.mulVec lam j / (∏ i, x₁ i ^ testG.src j i))) :=
  (exists_multistationarity_iff_sign_witness testG testSrc testInj testComplexes testPart
    testH31 testA testHA testHker testZ testHq testHflux).2 1 testM testHgen

/-- Forward direction: the sign witness gives multistationarity. -/
private theorem test_fwd : ∃ k x₁ x₂, IsMultistationarityWitness testG testZ k x₁ x₂ :=
  test_iff.mpr ⟨_, _, test_sign⟩

/-- Backward direction: multistationarity gives back a sign witness. -/
example : ∃ α σ, IsSignWitness testA testZ α σ := test_iff.mp test_fwd

/-- The cone generator yields positive coefficients. -/
example : ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < testM.mulVec lam j) :=
  test_part2.1

/-- The explicit forward construction and its stoichiometric equation. -/
example (a : Fin 2 → ℝ) (ha : ∀ i, (![1, 1] : Fin 2 → ℝ) i = 0 → 0 < a i) :
    ∃ k x₁ x₂, IsMultistationarityWitness testG testZ k x₁ x₂ ∧ x₂ - x₁ = ![1, 1] := by
  obtain ⟨lam, hlam_nonneg, hlam_pos⟩ := test_part2.1
  obtain ⟨hwit, hdiff, -⟩ :=
    test_part2.2.1 ![1, 1] ![1, 1] test_sign a ha lam hlam_nonneg hlam_pos
  exact ⟨_, _, _, hwit, hdiff⟩

/-- The converse recovers both states and the original rates from the sign and flux data. -/
example (k : Fin 2 → ℝ) (x₁ x₂ : Fin 2 → ℝ)
    (hwit : IsMultistationarityWitness testG testZ k x₁ x₂) :
    ∃ α σ, IsSignWitness testA testZ α σ ∧
      ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < testM.mulVec lam j) ∧
        x₁ = firstState α σ x₁ ∧ x₂ = (fun i => x₁ i * Real.exp (α i)) ∧
        k = (fun j => testM.mulVec lam j / (∏ i, x₁ i ^ testG.src j i)) := by
  obtain ⟨hsign, lam, hlam_nonneg, hlam_pos, hx₁, hx₂, hk⟩ :=
    test_part2.2.2 k x₁ x₂ hwit
  exact ⟨_, _, hsign, lam, hlam_nonneg, hlam_pos, hx₁, hx₂, hk⟩

private def conservationZ : Matrix (Fin 2) (Fin 1) ℤ := fun i _ => ![1, 1] i

private theorem no_sign : ¬ ∃ α σ, IsSignWitness testA conservationZ α σ := by
  rintro ⟨α, σ, hα0, _, hrow, hker, hsign⟩
  obtain ⟨t, ht⟩ := hrow
  have hα : ∀ i, α i = t 0 := by
    intro i
    have hi := congrFun ht i
    change (∑ j, (testA j i : ℝ) * t j) = α i at hi
    fin_cases i <;> simpa [testA, Fin.sum_univ_one] using hi.symm
  have ht0 : t 0 ≠ 0 := by
    intro h
    apply hα0
    funext i
    rw [hα i, h, Pi.zero_apply]
  have hsum : σ 0 + σ 1 = 0 := by
    have h0 := congrFun (LinearMap.mem_ker.mp hker) 0
    change (∑ i, (conservationZ i 0 : ℝ) * σ i) = 0 at h0
    simpa [conservationZ, Fin.sum_univ_two] using h0
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have hs : ∀ i, σ i < 0 := by
      intro i
      apply sign_eq_neg_one_iff.mp
      rw [← hsign i, hα i, sign_neg htneg]
    linarith [hs 0, hs 1]
  · have hs : ∀ i, 0 < σ i := by
      intro i
      apply sign_eq_one_iff.mp
      rw [← hsign i, hα i, sign_pos htpos]
    linarith [hs 0, hs 1]

/-- The actual conservation law makes the reversible pair monostationary. -/
example : ¬ ∃ k x₁ x₂, IsMultistationarityWitness testG conservationZ k x₁ x₂ := by
  have hiff := (exists_multistationarity_iff_sign_witness testG testSrc testInj
    testComplexes testPart testH31 testA testHA testHker conservationZ testHq testHflux).1
  exact fun h => no_sign (hiff.mp h)

/-- The catalyst occurs in both complexes of `X + C ⇌ Y + C`. -/
private def catSrc : Fin 2 → Fin 3 → ℕ := ![![1, 0, 1], ![0, 1, 1]]

private def catG : ReactionNetwork (Fin 3) (Fin 2) := ⟨catSrc, ![catSrc 1, catSrc 0]⟩

private def catA : Matrix (Fin 2) (Fin 3) ℤ := ![![1, 1, 0], ![0, 0, 1]]

private def catZ : Matrix (Fin 3) (Fin 1) ℤ := fun i _ => ![1, -1, 0] i

private theorem catInj : Function.Injective catSrc := by decide

private theorem catComplexes : Set.range catSrc = catG.complexes := by
  ext z
  simp only [ReactionNetwork.complexes, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact Or.inl ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j, rfl⟩
    · fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩

private theorem catH31 : ∀ k : Fin 2 → ℝ, (∀ j, 0 < k j) →
    ∃ b : Module.Basis (Fin 1) ℝ
      (LinearMap.ker (sigmaMap catSrc (complexPairRates catG catSrc k))),
      Condition31 catSrc (complexPairRates catG catSrc k) b testPart :=
  pairH31 catSrc catG rfl rfl 0 (by norm_num [catSrc])

private theorem catHA : LinearIndependent ℝ fun j i => ((catA j i : ℤ) : ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro t ht j
  have h0 := congrFun ht 0
  have h2 := congrFun ht 2
  norm_num [Fin.sum_univ_two, catA] at h0 h2
  fin_cases j
  · exact h0
  · exact h2

private theorem catHker : ∀ v : Fin 3 → ℝ,
    (∀ j, ∑ i, ((catA j i : ℤ) : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', testPart c = testPart c' ∧
        u = fun i => (catSrc c' i : ℝ) - catSrc c i} := by
  intro v
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    norm_num [catA, Fin.sum_univ_three] at h0 h1
    have hu : (fun i => (catSrc 0 i : ℝ) - catSrc 1 i) ∈
        Submodule.span ℝ {u | ∃ c c', testPart c = testPart c' ∧
          u = fun i => (catSrc c' i : ℝ) - catSrc c i} :=
      Submodule.subset_span ⟨1, 0, rfl, rfl⟩
    have heq : v = v 0 • (fun i => (catSrc 0 i : ℝ) - catSrc 1 i) := by
      funext i
      fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul, catSrc] <;> linarith
    rw [heq]
    exact Submodule.smul_mem _ _ hu
  · intro hmem j
    refine Submodule.span_induction
      (p := fun z _ => ∑ i, ((catA j i : ℤ) : ℝ) * z i = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨c, c', _, rfl⟩
      fin_cases j <;> fin_cases c <;> fin_cases c' <;>
        norm_num [catA, catSrc, Fin.sum_univ_three]
    · simp
    · intro z1 z2 _ _ ih1 ih2
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
    · intro r z _ ih
      simp only [Pi.smul_apply, smul_eq_mul]
      have hfactor : ∀ i, ((catA j i : ℤ) : ℝ) * (r * z i) =
          r * (((catA j i : ℤ) : ℝ) * z i) := fun i => by ring
      simp only [hfactor, ← Finset.mul_sum, ih, mul_zero]

private theorem catHgen : ∀ v : Fin 2 → ℝ,
    v ∈ fluxCone (stoichiometricMatrix catG) Set.univ ↔
      ∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧ testM.mulVec lam = v := by
  intro v
  have hcones : v ∈ fluxCone (stoichiometricMatrix catG) Set.univ ↔
      v ∈ fluxCone (stoichiometricMatrix testG) Set.univ := by
    constructor
    · intro h
      refine ⟨?_, h.2⟩
      funext i
      have hi := congrFun h.1 (Fin.castLE (by decide : 2 ≤ 3) i)
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometricMatrix,
          catG, catSrc, testG, testSrc, testProd] using hi
    · intro h
      refine ⟨?_, h.2⟩
      funext i
      fin_cases i
      · have hi := congrFun h.1 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometricMatrix,
          catG, catSrc, testG, testSrc, testProd] using hi
      · have hi := congrFun h.1 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometricMatrix,
          catG, catSrc, testG, testSrc, testProd] using hi
      · simp [Matrix.mulVec, dotProduct, stoichiometricMatrix, catG, catSrc]
  exact hcones.trans (testHgen v)

private theorem catHflux : ∀ j : Fin 2,
    ∃ v ∈ fluxCone (stoichiometricMatrix catG) Set.univ, v j ≠ 0 := by
  intro j
  refine ⟨testM.mulVec (fun _ => 1), (catHgen _).mpr ⟨fun _ => 1, fun _ => zero_le_one, rfl⟩, ?_⟩
  fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_one, testM]

private theorem cat_sign : IsSignWitness catA catZ ![1, 1, 0] ![1, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · refine ⟨![1, 0], ?_⟩
    funext i
    change (∑ j, (catA j i : ℝ) * (![1, 0] : Fin 2 → ℝ) j) = _
    fin_cases i <;> norm_num [catA, Fin.sum_univ_two]
  · rw [LinearMap.mem_ker]
    funext j
    change (∑ i, (catZ i j : ℝ) * (![1, 1, 0] : Fin 3 → ℝ) i) = 0
    fin_cases j
    norm_num [catZ, Fin.sum_univ_three]

/-- The theorem preserves the chosen catalyst concentration in both constructed states. -/
example (a : Fin 3 → ℝ) (ha : 0 < a 2) :
    ∃ k x₁ x₂, IsMultistationarityWitness catG catZ k x₁ x₂ ∧
      x₂ - x₁ = ![1, 1, 0] ∧ x₁ 2 = a 2 ∧ x₂ 2 = a 2 := by
  have hcon := (exists_multistationarity_iff_sign_witness catG catSrc catInj catComplexes
    testPart catH31 catA catHA catHker catZ testHq catHflux).2 1 testM catHgen
  obtain ⟨lam, hlam_nonneg, hlam_pos⟩ := hcon.1
  have ha' : ∀ i, (![1, 1, 0] : Fin 3 → ℝ) i = 0 → 0 < a i := by
    intro i hi
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · exact ha
  obtain ⟨hwit, hdiff, hzero⟩ :=
    hcon.2.1 ![1, 1, 0] ![1, 1, 0] cat_sign a ha' lam hlam_nonneg hlam_pos
  exact ⟨_, _, _, hwit, hdiff, hzero 2 (by norm_num)⟩

/-- The first state at a zero coordinate of `α`. -/
example : firstState (![1, 0] : Fin 2 → ℝ) (![2, 0] : Fin 2 → ℝ) (![5, 7] : Fin 2 → ℝ) 1 = 7 := by
  have hα : (![1, 0] : Fin 2 → ℝ) 1 = 0 := by simp
  simp only [firstState]
  rw [ite_eq_left hα]
  simp

/-- The first state away from zero coordinates of `α`. -/
example : firstState (![1, 0] : Fin 2 → ℝ) (![2, 0] : Fin 2 → ℝ) (![5, 7] : Fin 2 → ℝ) 0 =
    2 / (Real.exp 1 - 1) := by
  have hα : (![1, 0] : Fin 2 → ℝ) 0 ≠ 0 := by simp
  simp only [firstState]
  rw [ite_eq_right hα]
  norm_num

end DomainsTest.Biology.SignCriterionToricSteadyStates
