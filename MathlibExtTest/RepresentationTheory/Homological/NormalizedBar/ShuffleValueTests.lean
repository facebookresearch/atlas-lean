/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.RepresentationTheory.Homological.NormalizedBar.Linear
import MathlibExt.RepresentationTheory.Homological.NormalizedBar.ShuffleTuples
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleIndex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integral shuffle values with noncommuting group coefficients

The group is S₃, with s=(01) and t=(12). The signed (1,1) value has
coefficient st on both [s|t] and [t|s], with opposite signs; it has no ts
coefficient. Equal degree-one letters cancel over ℤ, while the unsigned
double of their basis word is nonzero.

For the (1,2) shuffle σ=(01)(02), the images of the input positions are
(2,0,1). Interleaving uses σ⁻¹ and produces [y₀,y₁,x]. The direct-permutation
control produces [y₁,x,y₀], and the actual shuffle map has coefficient 1
at the inverse-permutation word.
-/

noncomputable section

open Rep.NormalizedBar
open scoped TensorProduct

namespace MathlibExtTest.NormalizedBarShuffle

private abbrev G := Equiv.Perm (Fin 3)
private def s : G := Equiv.swap 0 1
private def t : G := Equiv.swap 1 2
private def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma s_ne_one : s ≠ 1 := by decide
private lemma t_ne_one : t ≠ 1 := by decide
private lemma st_ne_one : s * t ≠ 1 := by decide
private lemma st_ne_ts : s * t ≠ t * s := by decide
private lemma s_ne_t : s ≠ t := by decide
private lemma swapTwo_ne_one : swapTwo ≠ 1 := by decide

private def a : Fin 1 → G := fun _ => s
private def b : Fin 1 → G := fun _ => t
private def ab : Fin 2 → G := ![s, t]
private def ba : Fin 2 → G := ![t, s]
private def aa : Fin 2 → G := ![s, s]

private def aN : Tuple G 1 := ⟨a, by
  intro i
  fin_cases i
  exact s_ne_one⟩

private def bN : Tuple G 1 := ⟨b, by
  intro i
  fin_cases i
  exact t_ne_one⟩

private def abN : Tuple G 2 := ⟨ab, by
  intro i
  fin_cases i
  · exact s_ne_one
  · exact t_ne_one⟩

private def baN : Tuple G 2 := ⟨ba, by
  intro i
  fin_cases i
  · exact t_ne_one
  · exact s_ne_one⟩

private def aaN : Tuple G 2 := ⟨aa, by
  intro i
  fin_cases i <;> exact s_ne_one⟩

private lemma permTwo_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = swapTwo := by
  have hdistinct : σ (0 : Fin 2) ≠ σ 1 := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
  generalize h₀ : σ (0 : Fin 2) = x at hdistinct
  fin_cases x
  · have h₁ : σ (1 : Fin 2) = 1 := by
      generalize hh : σ (1 : Fin 2) = y at hdistinct ⊢
      fin_cases y
      · exact False.elim (hdistinct rfl)
      · rfl
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · have h₁ : σ (1 : Fin 2) = 0 := by
      generalize hh : σ (1 : Fin 2) = y at hdistinct ⊢
      fin_cases y
      · rfl
      · exact False.elim (hdistinct rfl)
    right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [swapTwo] using h₀
    · simpa [swapTwo] using h₁

private lemma shuffle11_any (σ : Equiv.Perm (Fin 2)) :
    AlgebraicTopology.EilenbergZilber.IsShuffle (p := 1) (q := 1) σ := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> simp at hij

open scoped Classical in
private lemma shuffles11 :
    Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 2) =>
          AlgebraicTopology.EilenbergZilber.IsShuffle (p := 1) (q := 1) σ) =
      {1, swapTwo} := by
  classical
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    exact permTwo_cases σ
  · intro _
    exact shuffle11_any σ

private lemma sign_swapTwo : Equiv.Perm.sign swapTwo = (-1 : ℤˣ) :=
  Equiv.Perm.sign_swap (by decide)

private lemma raw_shuffle11 (x y : Fin 1 → G) (hx hy : G) :
    shuffleLinear G 1 1
        (Finsupp.single x (MonoidAlgebra.single hx 1) ⊗ₜ[ℤ]
          Finsupp.single y (MonoidAlgebra.single hy 1)) =
      Finsupp.single (interleave x y 1) (MonoidAlgebra.single (hx * hy) 1) -
        Finsupp.single (interleave x y swapTwo) (MonoidAlgebra.single (hx * hy) 1) := by
  classical
  rw [shuffleLinear_basis]
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({swapTwo} : Finset (Equiv.Perm (Fin 2))) := by
    simpa only [Finset.mem_singleton] using Ne.symm swapTwo_ne_one
  rw [shuffles11, Finset.sum_insert hne, Finset.sum_singleton]
  simp [sign_swapTwo, Units.smul_def, sub_eq_add_neg]

private lemma normalized_shuffle11 (x y : Tuple G 1) (hx hy : G) :
    normalizedShuffleLinear G 1 1
        (Finsupp.single x (MonoidAlgebra.single hx 1) ⊗ₜ[ℤ]
          Finsupp.single y (MonoidAlgebra.single hy 1)) =
      Finsupp.single (interleaveTuple x y 1) (MonoidAlgebra.single (hx * hy) 1) -
        Finsupp.single (interleaveTuple x y swapTwo) (MonoidAlgebra.single (hx * hy) 1) := by
  classical
  rw [normalizedShuffleLinear_nonidentity_basis]
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({swapTwo} : Finset (Equiv.Perm (Fin 2))) := by
    simpa only [Finset.mem_singleton] using Ne.symm swapTwo_ne_one
  rw [shuffles11, Finset.sum_insert hne, Finset.sum_singleton]
  simp [sign_swapTwo, Units.smul_def, sub_eq_add_neg]
  change
    (Finsupp.single (interleaveTuple x y 1) (MonoidAlgebra.single (hx * hy) (1 : ℤ)) +
      -Finsupp.single (interleaveTuple x y swapTwo) (MonoidAlgebra.single (hx * hy) (1 : ℤ)) :
        Tuple G 2 →₀ MonoidAlgebra ℤ G) =
      Finsupp.single (interleaveTuple x y 1) (MonoidAlgebra.single (hx * hy) (1 : ℤ)) -
        Finsupp.single (interleaveTuple x y swapTwo) (MonoidAlgebra.single (hx * hy) (1 : ℤ))
  exact (sub_eq_add_neg _ _).symm

private lemma interleave_ab_one : interleave a b 1 = ab := by
  funext i
  fin_cases i <;> rfl

private lemma interleave_ab_swap : interleave a b swapTwo = ba := by
  funext i
  fin_cases i <;> rfl

private lemma interleaveN_ab_one : interleaveTuple aN bN 1 = abN :=
  Subtype.ext interleave_ab_one

private lemma interleaveN_ab_swap : interleaveTuple aN bN swapTwo = baN :=
  Subtype.ext interleave_ab_swap

private lemma abN_ne_baN : abN ≠ baN := by
  intro h
  have hh := congrArg (fun x : Tuple G 2 => x.val 0) h
  exact s_ne_t hh

private lemma signed_raw_value :
    shuffleLinear G 1 1
        (Finsupp.single a (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single b (MonoidAlgebra.single t 1)) =
      Finsupp.single ab (MonoidAlgebra.single (s * t) 1) -
        Finsupp.single ba (MonoidAlgebra.single (s * t) 1) := by
  rw [raw_shuffle11, interleave_ab_one, interleave_ab_swap]

private lemma signed_normalized_value :
    normalizedShuffleLinear G 1 1
        (Finsupp.single aN (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single bN (MonoidAlgebra.single t 1)) =
      Finsupp.single abN (MonoidAlgebra.single (s * t) 1) -
        Finsupp.single baN (MonoidAlgebra.single (s * t) 1) := by
  rw [normalized_shuffle11, interleaveN_ab_one, interleaveN_ab_swap]

example :
    shuffleLinear G 1 1
        (Finsupp.single a (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single b (MonoidAlgebra.single t 1)) =
      Finsupp.single ab (MonoidAlgebra.single (s * t) 1) -
        Finsupp.single ba (MonoidAlgebra.single (s * t) 1) :=
  signed_raw_value

example :
    normalizedShuffleLinear G 1 1
        (Finsupp.single aN (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single bN (MonoidAlgebra.single t 1)) =
      Finsupp.single abN (MonoidAlgebra.single (s * t) 1) -
        Finsupp.single baN (MonoidAlgebra.single (s * t) 1) :=
  signed_normalized_value

example :
    let v : Tuple G 2 →₀ MonoidAlgebra ℤ G :=
      normalizedShuffleLinear G 1 1
        (Finsupp.single aN (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single bN (MonoidAlgebra.single t 1))
    (v abN).coeff (s * t) = 1 ∧ (v baN).coeff (s * t) = -1 ∧
      (v abN).coeff (t * s) = 0 := by
  classical
  dsimp only
  rw [signed_normalized_value]
  change
    (((Finsupp.single abN (MonoidAlgebra.single (s * t) (1 : ℤ)) -
          Finsupp.single baN (MonoidAlgebra.single (s * t) (1 : ℤ))) :
        Tuple G 2 →₀ MonoidAlgebra ℤ G) abN).coeff (s * t) = 1 ∧
      (((Finsupp.single abN (MonoidAlgebra.single (s * t) (1 : ℤ)) -
          Finsupp.single baN (MonoidAlgebra.single (s * t) (1 : ℤ))) :
        Tuple G 2 →₀ MonoidAlgebra ℤ G) baN).coeff (s * t) = -1 ∧
      (((Finsupp.single abN (MonoidAlgebra.single (s * t) (1 : ℤ)) -
          Finsupp.single baN (MonoidAlgebra.single (s * t) (1 : ℤ))) :
        Tuple G 2 →₀ MonoidAlgebra ℤ G) abN).coeff (t * s) = 0
  simp only [Finsupp.sub_apply, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single, Finsupp.sub_apply]
  simp [Finsupp.single_apply, abN_ne_baN, Ne.symm abN_ne_baN, st_ne_ts, Ne.symm st_ne_ts]

private lemma diagonal_interleaves :
    interleaveTuple aN aN 1 = aaN ∧ interleaveTuple aN aN swapTwo = aaN := by
  constructor <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> rfl

example :
    normalizedShuffleLinear G 1 1
      (Finsupp.single aN (MonoidAlgebra.single (1 : G) 1) ⊗ₜ[ℤ]
        Finsupp.single aN (MonoidAlgebra.single (1 : G) 1)) = 0 := by
  rw [normalized_shuffle11, diagonal_interleaves.1, diagonal_interleaves.2]
  change (Finsupp.single aaN (MonoidAlgebra.single (1 : G) 1) :
      Tuple G 2 →₀ MonoidAlgebra ℤ G) -
    Finsupp.single aaN (MonoidAlgebra.single (1 : G) 1) = 0
  exact sub_self _

example :
    (2 : ℤ) •
      (Finsupp.single aaN (MonoidAlgebra.single (1 : G) 1) :
        Tuple G 2 →₀ MonoidAlgebra ℤ G) ≠ 0 := by
  classical
  intro h
  have hv := congrArg (fun f : Tuple G 2 →₀ MonoidAlgebra ℤ G => (f aaN).coeff (1 : G)) h
  norm_num [Finsupp.single_apply, MonoidAlgebra.coeff_single] at hv

example :
    shuffleLinear G 1 1
      (Finsupp.single a (MonoidAlgebra.single (1 : G) 1) ⊗ₜ[ℤ]
        Finsupp.single a (MonoidAlgebra.single (1 : G) 1)) = 0 := by
  have hi : interleave a a 1 = aa := by
    funext i
    fin_cases i <;> rfl
  have hs : interleave a a swapTwo = aa := by
    funext i
    fin_cases i <;> rfl
  rw [raw_shuffle11, hi, hs]
  simp

example :
    (2 : ℤ) •
      (Finsupp.single aa (MonoidAlgebra.single (1 : G) 1) :
        (Fin 2 → G) →₀ MonoidAlgebra ℤ G) ≠ 0 := by
  classical
  intro hh
  have hv := congrArg (fun f : (Fin 2 → G) →₀ MonoidAlgebra ℤ G => (f aa).coeff (1 : G)) hh
  norm_num [Finsupp.single_apply, MonoidAlgebra.coeff_single] at hv

private def cycleShuffle : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 0 2

private def a12 : Fin 1 → G := fun _ => s
private def b12 : Fin 2 → G := ![t, s * t]
private def inverseWord : Fin 3 → G := ![t, s * t, s]
private def directWord : Fin 3 → G := ![s * t, s, t]

private lemma cycle_images :
    cycleShuffle 0 = 2 ∧ cycleShuffle 1 = 0 ∧ cycleShuffle 2 = 1 := by decide

private lemma cycle_is_shuffle :
    AlgebraicTopology.EilenbergZilber.IsShuffle (p := 1) (q := 2) cycleShuffle := by
  constructor
  · intro i j hij
    fin_cases i
    fin_cases j
    simp at hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try norm_num at hij
    all_goals norm_num [cycleShuffle, Equiv.swap_apply_def]

private lemma cycle_interleave : interleave a12 b12 cycleShuffle = inverseWord := by
  funext i
  fin_cases i <;> rfl

private lemma cycle_direct : (Fin.addCases a12 b12) ∘ cycleShuffle = directWord := by
  funext i
  fin_cases i <;> rfl

private lemma inverse_ne_direct : inverseWord ≠ directWord := by decide

private lemma concat12_injective : Function.Injective (Fin.addCases a12 b12) := by
  unfold Function.Injective
  decide

private lemma interleave12_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin 3) => interleave a12 b12 σ) := by
  intro σ τ h
  ext i
  have hc := congrFun h (σ i)
  have hi : i = τ.symm (σ i) := by
    apply concat12_injective
    simpa only [interleave, Function.comp_apply, Equiv.symm_apply_apply] using hc
  have ht := congrArg τ hi
  simpa only [Equiv.apply_symm_apply] using congrArg Fin.val ht.symm

private lemma cycle_sign : Equiv.Perm.sign cycleShuffle = (1 : ℤˣ) := by
  rw [cycleShuffle, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  norm_num

private def readTriple (w : Fin 3 → G) (g : G) :
    ((Fin 3 → G) →₀ MonoidAlgebra ℤ G) →+ ℤ :=
  { toFun := fun f => (f w).coeff g
    map_zero' := by
      change (0 : G →₀ ℤ) g = 0
      exact Finsupp.zero_apply
    map_add' x y := by
      rw [Finsupp.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply] }

private lemma shuffle12_cycle_coordinate :
    readTriple inverseWord (s * t)
      (shuffleLinear G 1 2
        (Finsupp.single a12 (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single b12 (MonoidAlgebra.single t 1))) = 1 := by
  classical
  rw [shuffleLinear_basis]
  simp only [one_mul, one_smul, map_sum, map_zsmul]
  have hm : cycleShuffle ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 3) =>
        AlgebraicTopology.EilenbergZilber.IsShuffle (p := 1) (q := 2) σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycle_is_shuffle⟩
  have hsum :
      ∑ σ ∈ Finset.univ.filter
          (fun σ : Equiv.Perm (Fin 3) =>
            AlgebraicTopology.EilenbergZilber.IsShuffle (p := 1) (q := 2) σ),
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
          readTriple inverseWord (s * t)
            (Finsupp.single (interleave a12 b12 σ) (MonoidAlgebra.single (s * t) 1)) =
      ((Equiv.Perm.sign cycleShuffle : ℤˣ) : ℤ) •
        readTriple inverseWord (s * t)
          (Finsupp.single (interleave a12 b12 cycleShuffle)
            (MonoidAlgebra.single (s * t) 1)) := by
    apply Finset.sum_eq_single cycleShuffle
    · intro σ _ hne
      have hw : interleave a12 b12 σ ≠ inverseWord := by
        intro h
        exact hne (interleave12_injective (h.trans cycle_interleave.symm))
      simp [readTriple, Finsupp.single_apply, MonoidAlgebra.coeff_single, hw, Ne.symm hw]
    · intro hnot
      exact False.elim (hnot hm)
  rw [hsum, cycle_sign, cycle_interleave]
  simp [readTriple, Finsupp.single_apply, MonoidAlgebra.coeff_single]

example : cycleShuffle 0 = 2 ∧ cycleShuffle 1 = 0 ∧ cycleShuffle 2 = 1 :=
  cycle_images

example : AlgebraicTopology.EilenbergZilber.IsShuffle (p := 1) (q := 2) cycleShuffle :=
  cycle_is_shuffle

example : interleave a12 b12 cycleShuffle = inverseWord :=
  cycle_interleave

example : interleave a12 b12 cycleShuffle ≠ (Fin.addCases a12 b12) ∘ cycleShuffle := by
  rw [cycle_interleave, cycle_direct]
  exact inverse_ne_direct

example :
    readTriple inverseWord (s * t)
      (shuffleLinear G 1 2
        (Finsupp.single a12 (MonoidAlgebra.single s 1) ⊗ₜ[ℤ]
          Finsupp.single b12 (MonoidAlgebra.single t 1))) = 1 :=
  shuffle12_cycle_coordinate

end MathlibExtTest.NormalizedBarShuffle
