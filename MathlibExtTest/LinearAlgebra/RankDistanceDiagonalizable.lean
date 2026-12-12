/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.RankDistanceDiagonalizable
import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

open Module LinearMap
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace RankDistanceTest

namespace RationalChains

private abbrev Space (d : Fin 2 → ℕ) := (Σ i, Fin (d i + 1)) → ℚ
private noncomputable def chainMap (d : Fin 2 → ℕ) (a : Fin 2 → ℚ) : End ℚ (Space d) :=
  let b := Pi.basisFun ℚ (Σ i, Fin (d i + 1))
  b.constr ℚ fun ⟨i, j⟩ => Fin.cases (a i • b ⟨i, 0⟩)
    (fun h => a i • b ⟨i, h.succ⟩ + b ⟨i, h.castSucc⟩) j

private abbrev costs {V : Type*} [AddCommGroup V] [Module ℚ V] (A : End ℚ V) :=
  {r : ℕ | ∃ D : End ℚ V, (∃ (b : Basis (Fin (finrank ℚ V)) ℚ V)
    (c : Fin (finrank ℚ V) → ℚ), ∀ i, D (b i) = c i • b i) ∧ finrank ℚ (range (A - D)) = r}

private lemma two_chains (d : Fin 2 → ℕ) (a : Fin 2 → ℚ) :
    IsLeast (costs (chainMap d a))
      (Finset.univ.sup fun i : Fin 2 => Nat.card {j : Fin 2 // a j = a i ∧ 1 ≤ d j}) := by
  let b := Pi.basisFun ℚ (Σ i, Fin (d i + 1))
  apply (chainMap d a).isLeast_rank_sub_diagonalizable_of_jordanBasis d a b
  · intro i; simp [chainMap, b]
  · intro i j; simp [chainMap, b]

-- Both examples have two size-two blocks. At one eigenvalue both chains need a change;
-- at distinct eigenvalues one rank-one perturbation works simultaneously.
example : IsLeast (costs (chainMap (fun _ => 1) (fun _ => 0))) 2 := by
  convert two_chains (fun _ => 1) (fun _ => 0) using 1
  simp only [Nat.card_eq_fintype_card]
  decide

example : IsLeast (costs (chainMap (fun _ => 1) (![0, 1] : Fin 2 → ℚ))) 1 := by
  convert two_chains (fun _ => 1) (![0, 1] : Fin 2 → ℚ) using 1
  simp only [Nat.card_eq_fintype_card]
  decide

-- Size-one blocks do not contribute even when their eigenvalues coincide.
example : IsLeast (costs (chainMap (fun _ => 0) (fun _ => 0))) 0 := by
  convert two_chains (fun _ => 0) (fun _ => 0) using 1
  simp only [Nat.card_eq_fintype_card]
  decide

-- A length-five chain counts once, not four times; the singleton at the same label adds nothing.
example : IsLeast (costs (chainMap (![4, 0] : Fin 2 → ℕ) (fun _ => 0))) 1 := by
  convert two_chains (![4, 0] : Fin 2 → ℕ) (fun _ => 0) using 1
  simp only [Nat.card_eq_fintype_card]
  decide

end RationalChains

namespace FiniteField

private abbrev JB {K : Type*} [Field K] (s : ℕ) (u : K) := (jordanBlock s u).mulVecLin
private abbrev Diag {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : End K V) :=
  ∃ (b : Basis (Fin (finrank K V)) K V) (c : Fin (finrank K V) → K), ∀ j, D (b j) = c j • b j
private abbrev Near {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : End K V) (k : ℕ) :=
  ∃ D : End K V, Diag D ∧ finrank K (range (A-D)) ≤ k

private abbrev K := ZMod 2
private abbrev V := Fin 4 → K
private abbrev A : End K V := JB 4 (0 : K)

private theorem shift_apply (v : V) : A v = ![v 1, v 2, v 3, 0] := by
  funext i
  fin_cases i <;> simp [A, JB, Matrix.mulVecLin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, jordanBlock]

private theorem eq_zero_of_first_zero_of_shift_zero {v : V} (h₀ : v 0 = 0) (h : A v = 0) :
    v = 0 := by
  rw [shift_apply] at h
  have h₁ : v 1 = 0 := congrFun h 0
  have h₂ : v 2 = 0 := congrFun h 1
  have h₃ : v 3 = 0 := congrFun h 2
  funext i
  fin_cases i <;> assumption

private theorem eq_zero_of_shift_fixed {v : V} (h : A v = v) : v = 0 := by
  rw [shift_apply] at h
  have h₃ : v 3 = 0 := (congrFun h 3).symm
  have h₂ : v 2 = 0 := (congrFun h 2).symm.trans h₃
  have h₁ : v 1 = 0 := (congrFun h 1).symm.trans h₂
  have h₀ : v 0 = 0 := (congrFun h 0).symm.trans h₁
  funext i
  fin_cases i <;> assumption

/-- Over the two-element field every diagonalizable map is a projection. -/
private theorem square_eq_self_of_diag {D : End K V} (hD : Diag D) : D ∘ₗ D = D := by
  obtain ⟨b, c, h⟩ := hD
  apply b.ext
  intro i
  rw [LinearMap.comp_apply, h, map_smul, h]
  have two_values : ∀ t : K, t = 0 ∨ t = 1 := by decide +kernel
  rcases two_values (c i) with h | h <;> simp [h]

/-- The canonical size-four nilpotent Jordan block over `ZMod 2` is at rank distance
at least two from every map diagonalizable over that same field. -/
private theorem two_le_rank_sub_diag_JB_four_zmod_two
    (D : End (ZMod 2) (Fin 4 → ZMod 2)) (hD : Diag D) :
    2 ≤ finrank (ZMod 2) (range (JB 4 (0 : ZMod 2) - D)) := by
  let E := A - D
  -- On ker D, E acts as the shift: one more coordinate recovers the input.
  let f : D.ker →ₗ[K] K × E.range :=
    ((LinearMap.proj 0).comp D.ker.subtype).prod (E.rangeRestrict.comp D.ker.subtype)
  have hf : Function.Injective f := by
    apply ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
    intro v hv
    have h₀ : (v : V) 0 = 0 := congrArg Prod.fst hv
    have hE : E v = 0 := congrArg (fun p : K × E.range => (p.2 : V)) hv
    have hDv : D v = 0 := v.property
    apply Subtype.ext
    apply eq_zero_of_first_zero_of_shift_zero h₀
    simpa [E, hDv] using hE
  have hk := finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod, Module.finrank_self] at hk
  -- On range D, D is the identity and the shift has no nonzero fixed vector.
  let g : D.range →ₗ[K] E.range := E.rangeRestrict.comp D.range.subtype
  have hg : Function.Injective g := by
    apply ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
    rintro ⟨_, w, rfl⟩ hv
    have hE : E (D w) = 0 := congrArg Subtype.val hv
    have hfix : D (D w) = D w := DFunLike.congr_fun (square_eq_self_of_diag hD) w
    apply Subtype.ext
    apply eq_zero_of_shift_fixed
    exact (sub_eq_zero.mp hE).trans hfix
  have hr := finrank_le_finrank_of_injective hg
  have hd := D.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  change finrank K D.range + finrank K D.ker = 4 at hd
  change 2 ≤ finrank K E.range
  omega

/-- Two diagonalizable two-dimensional blocks, each sending `(x,y)` to `(y,y)`. -/
private def splitProjection : End K V where
  toFun v := ![v 1, v 1, v 3, v 3]
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' a v := by funext i; fin_cases i <;> rfl

/-- Sends the standard basis to `e₀, e₀+e₁, e₂, e₂+e₃`, an eigenbasis of `splitProjection`. -/
private def shear : V ≃ₗ[K] V where
  toFun v := ![v 0 + v 1, v 1, v 2 + v 3, v 3]
  invFun v := ![v 0 - v 1, v 1, v 2 - v 3, v 3]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' a v := by funext i; fin_cases i <;> simp [mul_add]

private theorem diag_splitProjection : Diag splitProjection := by
  unfold Diag
  rw [show finrank K V = 4 by simp [V]]
  refine ⟨(Pi.basisFun K (Fin 4)).map shear, ![0, 1, 0, 1], ?_⟩
  intro j
  simp only [Basis.map_apply, Pi.basisFun_apply]
  fin_cases j <;> funext i <;> fin_cases i <;> decide +kernel

/-- The lower bound is attained. The difference from `splitProjection` has only
its second and fourth coordinates possibly nonzero. -/
private theorem near_JB_four_zmod_two : Near (JB 4 (0 : ZMod 2)) 2 := by
  refine ⟨splitProjection, diag_splitProjection, ?_⟩
  let E := A - splitProjection
  let f : E.range →ₗ[K] K × K :=
    ((LinearMap.proj 1).prod (LinearMap.proj 3)).comp E.range.subtype
  have hf : Function.Injective f := by
    apply ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
    rintro ⟨_, v, rfl⟩ hv
    have h₁ : E v 1 = 0 := congrArg Prod.fst hv
    have h₃ : E v 3 = 0 := congrArg Prod.snd hv
    apply Subtype.ext
    change E v = 0
    funext i
    fin_cases i
    · exact sub_eq_zero.mpr (congrFun (shift_apply v) 0)
    · exact h₁
    · exact sub_eq_zero.mpr (congrFun (shift_apply v) 2)
    · exact h₃
  have hr := finrank_le_finrank_of_injective hf
  simpa only [Module.finrank_prod, Module.finrank_self] using hr

-- A single size-four block over the two-element field is at distance two, not one.
example :
    IsLeast {k : ℕ | Near (JB 4 (0 : ZMod 2)) k} 2 := by
  refine ⟨near_JB_four_zmod_two, ?_⟩
  rintro k ⟨D, hD, hr⟩
  exact (two_le_rank_sub_diag_JB_four_zmod_two D hD).trans hr

end FiniteField

end RankDistanceTest
