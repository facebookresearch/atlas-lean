/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlgebraicCurvatureTensor

import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The dimension of the space of algebraic curvature tensors

On a real inner product space `V` of finite dimension `n`, the algebraic curvature tensors
(`IsAlgebraicCurvatureTensor`) form a subspace `AlgebraicCurvatureTensor.submodule V` of the
4-linear forms on `V`, of dimension `n² (n² - 1) / 12`. The inner product plays no role here: the
statement is about 4-linear forms with the symmetries of a curvature tensor.

The proof works with the components of a 4-linear form in a basis indexed by `Fin n`. The
components that are antisymmetric in each pair of indices and symmetric under exchange of the
pairs correspond to the functions on unordered pairs of strictly increasing index pairs, a space of
dimension `C(C(n, 2) + 1, 2)`. On these, the cyclic sum over the first three indices is onto the
alternating components, which correspond to the functions on `4`-element subsets of `Fin n` and
form a space of dimension `C(n, 4)` (an alternating component array `A` is hit by `A / 3`). Its
kernel is the space of algebraic curvature tensors, and rank–nullity gives the formula.

## Main definitions

* `AlgebraicCurvatureTensor.submodule V`: the subspace of algebraic curvature tensors among the
  4-linear forms on `V`.

## Main results

* `AlgebraicCurvatureTensor.finrank_submodule`: its dimension is `n² (n² - 1) / 12`, with
  `n = finrank ℝ V` (an exact division in `ℕ`);
  `AlgebraicCurvatureTensor.finrank_submodule_mul_twelve` and
  `AlgebraicCurvatureTensor.finrank_submodule_real` give the identity without division, in `ℕ` and
  in `ℝ`.
* `AlgebraicCurvatureTensor.finrank_submodule_of_finrank_le_one`,
  `AlgebraicCurvatureTensor.finrank_submodule_of_finrank_eq_two`,
  `AlgebraicCurvatureTensor.finrank_submodule_of_finrank_eq_three`: the dimension is `0` for
  `n ≤ 1`, `1` for `n = 2` and `6` for `n = 3`.
* `IsAlgebraicCurvatureTensor.eq_zero_of_finrank_le_one`: for `n ≤ 1`, every algebraic curvature
  tensor is zero.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Proposition 7.21, and the dimension
  statements of Corollary 7.25, for a real inner product space of dimension `n`.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace AlgebraicCurvatureTensor

section Components

variable {n : ℕ}

/-! ### Component arrays with the symmetries of a curvature tensor -/

private def IsCurvatureComponent
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j l m, T i j l m = - T j i l m) ∧
  (∀ i j l m, T i j l m = - T i j m l) ∧
  (∀ i j l m, T i j l m = T l m i j) ∧
  (∀ i j l m, T i j l m + T j l i m + T l i j m = 0)

private theorem isCurvatureComponent_zero :
    IsCurvatureComponent (n := n)
      (fun _ _ _ _ => (0 : ℝ)) := by
  refine ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩

private theorem isCurvatureComponent_add {T U : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : IsCurvatureComponent T)
    (hU : IsCurvatureComponent U) :
    IsCurvatureComponent (fun i j l m => T i j l m + U i j l m) := by
  refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_,
    fun i j l m => ?_⟩
  · have h1 := hT.1 i j l m
    have h2 := hU.1 i j l m
    linarith
  · have h1 := hT.2.1 i j l m
    have h2 := hU.2.1 i j l m
    linarith
  · have h1 := hT.2.2.1 i j l m
    have h2 := hU.2.2.1 i j l m
    linarith
  · have h1 := hT.2.2.2 i j l m
    have h2 := hU.2.2.2 i j l m
    linarith

private theorem isCurvatureComponent_smul (c : ℝ)
    {T : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : IsCurvatureComponent T) :
    IsCurvatureComponent (fun i j l m => c * T i j l m) := by
  refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_,
    fun i j l m => ?_⟩
  · change c * T i j l m = -(c * T j i l m)
    rw [hT.1 i j l m]; ring
  · change c * T i j l m = -(c * T i j m l)
    rw [hT.2.1 i j l m]; ring
  · change c * T i j l m = c * T l m i j
    rw [hT.2.2.1 i j l m]
  · change c * T i j l m + c * T j l i m + c * T l i j m = 0
    have h := hT.2.2.2 i j l m
    have : c * T i j l m + c * T j l i m + c * T l i j m =
        c * (T i j l m + T j l i m + T l i j m) := by ring
    rw [this, h, mul_zero]

private def curvatureComponentSubmodule (n : ℕ) :
    Submodule ℝ (Fin n → Fin n → Fin n → Fin n → ℝ) where
  carrier := {T | IsCurvatureComponent T}
  add_mem' := by
    intro T U hT hU
    exact isCurvatureComponent_add hT hU
  zero_mem' := isCurvatureComponent_zero
  smul_mem' := by
    intro c T hT
    have h := isCurvatureComponent_smul c hT
    exact h

private def IsPairSymmetricComponent
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j l m, T i j l m = - T j i l m) ∧
  (∀ i j l m, T i j l m = - T i j m l) ∧
  (∀ i j l m, T i j l m = T l m i j)

private theorem isCurvatureComponent_iff
    {T : Fin n → Fin n → Fin n → Fin n → ℝ} :
    IsCurvatureComponent T ↔
      IsPairSymmetricComponent T ∧
        ∀ i j l m, T i j l m + T j l i m + T l i j m = 0 := by
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
  · intro h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

private def pairSymmetricSubmodule (n : ℕ) :
    Submodule ℝ (Fin n → Fin n → Fin n → Fin n → ℝ) where
  carrier := {T | IsPairSymmetricComponent T}
  add_mem' := by
    intro T U hT hU
    refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_⟩
    · have h1 := hT.1 i j l m
      have h2 := hU.1 i j l m
      change T i j l m + U i j l m = -(T j i l m + U j i l m)
      linarith
    · have h1 := hT.2.1 i j l m
      have h2 := hU.2.1 i j l m
      change T i j l m + U i j l m = -(T i j m l + U i j m l)
      linarith
    · have h1 := hT.2.2 i j l m
      have h2 := hU.2.2 i j l m
      change T i j l m + U i j l m = T l m i j + U l m i j
      linarith
  zero_mem' := by
    refine ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ _ _ _ => by simp⟩
  smul_mem' := by
    intro c T hT
    refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_⟩
    · change c * T i j l m = -(c * T j i l m)
      rw [hT.1 i j l m]; ring
    · change c * T i j l m = -(c * T i j m l)
      rw [hT.2.1 i j l m]; ring
    · change c * T i j l m = c * T l m i j
      rw [hT.2.2 i j l m]

private def alternatingComponentSubmodule (n : ℕ) :
    Submodule ℝ (Fin n → Fin n → Fin n → Fin n → ℝ) where
  carrier := {A | (∀ i j l m, A i j l m = - A j i l m) ∧
    (∀ i j l m, A i j l m = - A i l j m) ∧
    (∀ i j l m, A i j l m = - A i j m l)}
  add_mem' := by
    intro A B hA hB
    refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_⟩
    · have h1 := hA.1 i j l m
      have h2 := hB.1 i j l m
      change A i j l m + B i j l m = -(A j i l m + B j i l m)
      linarith
    · have h1 := hA.2.1 i j l m
      have h2 := hB.2.1 i j l m
      change A i j l m + B i j l m = -(A i l j m + B i l j m)
      linarith
    · have h1 := hA.2.2 i j l m
      have h2 := hB.2.2 i j l m
      change A i j l m + B i j l m = -(A i j m l + B i j m l)
      linarith
  zero_mem' := by
    refine ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ _ _ _ => by simp⟩
  smul_mem' := by
    intro c A hA
    refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_⟩
    · change c * A i j l m = -(c * A j i l m)
      rw [hA.1 i j l m]; ring
    · change c * A i j l m = -(c * A i l j m)
      rw [hA.2.1 i j l m]; ring
    · change c * A i j l m = -(c * A i j m l)
      rw [hA.2.2 i j l m]; ring

private theorem fintype_card_finset_card_subtype (k : ℕ) :
    Fintype.card { s : Finset (Fin n) // s.card = k } = Nat.choose n k := by
  simp [Fintype.card_finset_len]

/-! ### Pair-symmetric component arrays

They correspond to the functions on unordered pairs of strictly increasing index pairs. -/

private def orderedPair {i j : Fin n} (h : i ≠ j) :
    { p : Fin n × Fin n // p.1 < p.2 } :=
  if hlt : i < j then ⟨(i, j), hlt⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private theorem orderedPair_of_lt {i j : Fin n} (h : i ≠ j) (hlt : i < j) :
    orderedPair h = ⟨(i, j), hlt⟩ := by
  unfold orderedPair
  rw [dite_eq_left hlt]

private theorem orderedPair_of_gt {i j : Fin n} (h : i ≠ j) (hgt : j < i) :
    orderedPair h = ⟨(j, i), hgt⟩ := by
  unfold orderedPair
  rw [dite_eq_right (not_lt.mpr hgt.le)]

private def pairSign (i j : Fin n) : ℝ :=
  if i < j then 1 else -1

private theorem pairSign_of_lt {i j : Fin n} (hlt : i < j) :
    pairSign i j = 1 := by
  unfold pairSign
  rw [ite_eq_left hlt]

private theorem pairSign_of_gt {i j : Fin n} (hgt : j < i) :
    pairSign i j = -1 := by
  unfold pairSign
  rw [ite_eq_right (not_lt.mpr hgt.le)]

private theorem pairSign_symm {i j : Fin n} (h : i ≠ j) :
    pairSign j i = - pairSign i j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rw [pairSign_of_lt hlt, pairSign_of_gt hlt]
  · exact absurd heq h
  · rw [pairSign_of_gt hgt, pairSign_of_lt hgt]
    ring

private theorem orderedPair_comm {i j : Fin n} (h1 : i ≠ j) (h2 : j ≠ i) :
    orderedPair h2 = orderedPair h1 := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rw [orderedPair_of_lt h1 hlt, orderedPair_of_gt h2 hlt]
  · exact absurd heq h1
  · rw [orderedPair_of_gt h1 hgt, orderedPair_of_lt h2 hgt]

private def pairTensorOfSym (f : Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ)
    (i j l m : Fin n) : ℝ :=
  if h1 : i = j then 0
  else if h2 : l = m then 0
  else pairSign i j * pairSign l m *
    f (Sym2.mk (orderedPair h1) (orderedPair h2))

private theorem pairTensorOfSym_fst_eq {f : Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ}
    (i l m : Fin n) :
    pairTensorOfSym f i i l m = 0 := by
  unfold pairTensorOfSym
  rw [dite_eq_left rfl]

private theorem pairTensorOfSym_snd_eq {f : Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ}
    (i j l : Fin n) :
    pairTensorOfSym f i j l l = 0 := by
  unfold pairTensorOfSym
  by_cases hij : i = j
  · rw [dite_eq_left hij]
  · rw [dite_eq_right hij, dite_eq_left rfl]

private theorem pairTensorOfSym_swap_fst {f : Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ}
    (i j l m : Fin n) :
    pairTensorOfSym f i j l m = - pairTensorOfSym f j i l m := by
  by_cases hij : i = j
  · subst hij
    simp only [pairTensorOfSym_fst_eq, neg_zero]
  · by_cases hlm : l = m
    · subst hlm
      simp only [pairTensorOfSym_snd_eq, neg_zero]
    · have hji : j ≠ i := fun hEq => hij hEq.symm
      unfold pairTensorOfSym
      rw [dite_eq_right hij, dite_eq_right hlm, dite_eq_right hji, dite_eq_right hlm,
        orderedPair_comm hij hji, pairSign_symm hij]
      ring

private theorem pairTensorOfSym_swap_snd {f : Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ}
    (i j l m : Fin n) :
    pairTensorOfSym f i j l m = - pairTensorOfSym f i j m l := by
  by_cases hij : i = j
  · subst hij
    simp only [pairTensorOfSym_fst_eq, neg_zero]
  · by_cases hlm : l = m
    · subst hlm
      simp only [pairTensorOfSym_snd_eq, neg_zero]
    · have hml : m ≠ l := fun hEq => hlm hEq.symm
      unfold pairTensorOfSym
      rw [dite_eq_right hij, dite_eq_right hlm, dite_eq_right hij, dite_eq_right hml,
        orderedPair_comm hlm hml, pairSign_symm hlm]
      ring

private theorem pairTensorOfSym_pair_symm {f : Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ}
    (i j l m : Fin n) :
    pairTensorOfSym f i j l m = pairTensorOfSym f l m i j := by
  by_cases hij : i = j
  · subst hij
    rw [pairTensorOfSym_fst_eq, pairTensorOfSym_snd_eq]
  · by_cases hlm : l = m
    · subst hlm
      rw [pairTensorOfSym_snd_eq, pairTensorOfSym_fst_eq]
    · unfold pairTensorOfSym
      rw [dite_eq_right hij, dite_eq_right hlm, dite_eq_right hlm, dite_eq_right hij, Sym2.eq_swap]
      ring

private noncomputable def pairSymmetricEquiv (n : ℕ) :
    pairSymmetricSubmodule n ≃ₗ[ℝ]
      (Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ) where
  toFun := fun T => Sym2.lift
    ⟨fun (p q : { p : Fin n × Fin n // p.1 < p.2 }) => T.1 p.1.1 p.1.2 q.1.1 q.1.2,
      fun p q => T.2.2.2 p.1.1 p.1.2 q.1.1 q.1.2⟩
  map_add' := by
    intro T U
    funext s
    induction s using Sym2.inductionOn with
    | _ p q => simp [Sym2.lift_mk]
  map_smul' := by
    intro c T
    funext s
    induction s using Sym2.inductionOn with
    | _ p q => simp [Sym2.lift_mk]
  invFun := fun f => ⟨pairTensorOfSym f, by
    exact ⟨fun i j l m => pairTensorOfSym_swap_fst i j l m,
      fun i j l m => pairTensorOfSym_swap_snd i j l m,
      fun i j l m => pairTensorOfSym_pair_symm i j l m⟩⟩
  left_inv := by
    intro T
    apply Subtype.ext
    funext i j l m
    change pairTensorOfSym (Sym2.lift
        ⟨fun (p q : { p : Fin n × Fin n // p.1 < p.2 }) => T.1 p.1.1 p.1.2 q.1.1 q.1.2,
          fun p q => T.2.2.2 p.1.1 p.1.2 q.1.1 q.1.2⟩) i j l m
      = T.1 i j l m
    by_cases hij : i = j
    · subst hij
      rw [pairTensorOfSym_fst_eq]
      have h0 : T.1 i i l m = - T.1 i i l m := T.2.1 i i l m
      linarith
    · by_cases hlm : l = m
      · subst hlm
        rw [pairTensorOfSym_snd_eq]
        have h0 : T.1 i j l l = - T.1 i j l l := T.2.2.1 i j l l
        linarith
      · unfold pairTensorOfSym
        rw [dite_eq_right hij, dite_eq_right hlm]
        rcases lt_trichotomy i j with hij' | hij'' | hij'''
        · rcases lt_trichotomy l m with hlm' | hlm'' | hlm'''
          · rw [orderedPair_of_lt hij hij', orderedPair_of_lt hlm hlm',
              pairSign_of_lt hij', pairSign_of_lt hlm']
            show (1 : ℝ) * 1 * Sym2.lift
                ⟨fun (p q : { p : Fin n × Fin n // p.1 < p.2 }) => T.1 p.1.1 p.1.2 q.1.1 q.1.2,
                  fun p q => T.2.2.2 p.1.1 p.1.2 q.1.1 q.1.2⟩
                (Sym2.mk ⟨(i, j), hij'⟩ ⟨(l, m), hlm'⟩) = T.1 i j l m
            rw [Sym2.lift_mk]
            change (1 : ℝ) * 1 * T.1 i j l m = T.1 i j l m
            rw [one_mul, one_mul]
          · exact absurd hlm'' hlm
          · rw [orderedPair_of_lt hij hij', orderedPair_of_gt hlm hlm''',
              pairSign_of_lt hij', pairSign_of_gt hlm''']
            show (1 : ℝ) * (-1) * Sym2.lift
                ⟨fun (p q : { p : Fin n × Fin n // p.1 < p.2 }) => T.1 p.1.1 p.1.2 q.1.1 q.1.2,
                  fun p q => T.2.2.2 p.1.1 p.1.2 q.1.1 q.1.2⟩
                (Sym2.mk ⟨(i, j), hij'⟩ ⟨(m, l), hlm'''⟩) = T.1 i j l m
            rw [Sym2.lift_mk]
            have hsymm := T.2.2.1 i j m l
            linarith
        · exact absurd hij'' hij
        · rcases lt_trichotomy l m with hlm' | hlm'' | hlm'''
          · rw [orderedPair_of_gt hij hij''', orderedPair_of_lt hlm hlm',
              pairSign_of_gt hij''', pairSign_of_lt hlm']
            show (-1 : ℝ) * 1 * Sym2.lift
                ⟨fun (p q : { p : Fin n × Fin n // p.1 < p.2 }) => T.1 p.1.1 p.1.2 q.1.1 q.1.2,
                  fun p q => T.2.2.2 p.1.1 p.1.2 q.1.1 q.1.2⟩
                (Sym2.mk ⟨(j, i), hij'''⟩ ⟨(l, m), hlm'⟩) = T.1 i j l m
            rw [Sym2.lift_mk]
            have hsymm := T.2.1 j i l m
            linarith
          · exact absurd hlm'' hlm
          · rw [orderedPair_of_gt hij hij''', orderedPair_of_gt hlm hlm''',
              pairSign_of_gt hij''', pairSign_of_gt hlm''']
            show (-1 : ℝ) * (-1) * Sym2.lift
                ⟨fun (p q : { p : Fin n × Fin n // p.1 < p.2 }) => T.1 p.1.1 p.1.2 q.1.1 q.1.2,
                  fun p q => T.2.2.2 p.1.1 p.1.2 q.1.1 q.1.2⟩
                (Sym2.mk ⟨(j, i), hij'''⟩ ⟨(m, l), hlm'''⟩) = T.1 i j l m
            rw [Sym2.lift_mk]
            have h1 := T.2.1 j i l m
            have h2 := T.2.2.1 j i m l
            linarith
  right_inv := by
    intro f
    funext s
    induction s using Sym2.inductionOn with
    | _ p q =>
      change Sym2.lift
          ⟨fun (a b : { p : Fin n × Fin n // p.1 < p.2 }) =>
            pairTensorOfSym f a.1.1 a.1.2 b.1.1 b.1.2,
            fun a b => pairTensorOfSym_pair_symm a.1.1 a.1.2 b.1.1 b.1.2⟩
          (Sym2.mk p q) = f (Sym2.mk p q)
      rw [Sym2.lift_mk]
      have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hq : q.1.1 ≠ q.1.2 := ne_of_lt q.2
      change pairTensorOfSym f p.1.1 p.1.2 q.1.1 q.1.2 = f (Sym2.mk p q)
      unfold pairTensorOfSym
      rw [dite_eq_right hp, dite_eq_right hq, orderedPair_of_lt hp p.2,
        orderedPair_of_lt hq q.2, pairSign_of_lt p.2, pairSign_of_lt q.2]
      show (1 : ℝ) * 1 * f (Sym2.mk ⟨(p.1.1, p.1.2), p.2⟩
        ⟨(q.1.1, q.1.2), q.2⟩) = f (Sym2.mk p q)
      simp

private def pairFinsetEquiv (n : ℕ) :
    { p : Fin n × Fin n // p.1 < p.2 } ≃
      { s : Finset (Fin n) // s.card = 2 } where
  toFun := fun p => ⟨{p.1.1, p.1.2}, by
    rw [Finset.card_pair]
    exact ne_of_lt p.2⟩
  invFun := fun s =>
    ⟨(s.1.orderEmbOfFin s.2 0, s.1.orderEmbOfFin s.2 1), by
      exact (s.1.orderEmbOfFin s.2).strictMono (by decide : (0 : Fin 2) < 1)⟩
  left_inv := by
    intro p
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hmono : StrictMono ![a, b] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    have hmem : ∀ x : Fin 2, ![a, b] x ∈ ({a, b} : Finset (Fin n)) := by
      intro x
      fin_cases x <;> simp
    have hf : ![a, b] = ({a, b} : Finset (Fin n)).orderEmbOfFin
        (Finset.card_pair (ne_of_lt hab)) :=
      Finset.orderEmbOfFin_unique _ hmem hmono
    apply Subtype.ext
    apply Prod.ext
    · change (({a, b} : Finset (Fin n)).orderEmbOfFin _ 0) = a
      rw [← hf]
      rfl
    · change (({a, b} : Finset (Fin n)).orderEmbOfFin _ 1) = b
      rw [← hf]
      rfl
  right_inv := by
    intro s
    apply Subtype.ext
    change ({s.1.orderEmbOfFin s.2 0, s.1.orderEmbOfFin s.2 1} : Finset (Fin n))
      = s.1
    have himg : Finset.image (s.1.orderEmbOfFin s.2) Finset.univ
        = {s.1.orderEmbOfFin s.2 0, s.1.orderEmbOfFin s.2 1} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    exact himg.symm.trans (Finset.image_orderEmbOfFin_univ s.1 s.2)

private theorem pairSymmetricSubmodule_finrank :
    Module.finrank ℝ (pairSymmetricSubmodule n)
      = Nat.choose (Nat.choose n 2 + 1) 2 := by
  have h1 : Module.finrank ℝ (pairSymmetricSubmodule n)
      = Module.finrank ℝ (Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ) :=
    LinearEquiv.finrank_eq (pairSymmetricEquiv n)
  have h2 : Module.finrank ℝ (Sym2 { p : Fin n × Fin n // p.1 < p.2 } → ℝ)
      = Fintype.card (Sym2 { p : Fin n × Fin n // p.1 < p.2 }) :=
    Module.finrank_pi ℝ
  have h3 : Fintype.card { p : Fin n × Fin n // p.1 < p.2 }
      = Nat.choose n 2 := by
    rw [Fintype.card_congr (pairFinsetEquiv n),
      fintype_card_finset_card_subtype]
  rw [h1, h2, Sym2.card, h3]

/-! ### Alternating component arrays

They correspond to the functions on `4`-element subsets of the index set. -/

private def indexSign (a b : Fin n) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private theorem indexSign_of_lt {a b : Fin n} (hlt : a < b) :
    indexSign a b = 1 := by
  unfold indexSign
  rw [ite_eq_left hlt]

private theorem indexSign_of_gt {a b : Fin n} (hgt : b < a) :
    indexSign a b = -1 := by
  unfold indexSign
  rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]

private theorem indexSign_apply_of_ne {a b : Fin n} (h : a ≠ b) :
    indexSign a b = if a < b then (1 : ℝ) else -1 := by
  unfold indexSign
  by_cases hlt : a < b
  · rw [ite_eq_left hlt, ite_eq_left hlt]
  · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    rw [ite_eq_right hlt, ite_eq_left hgt, ite_eq_right hlt]

private theorem indexSign_swap (a b : Fin n) :
    indexSign b a = - indexSign a b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · rw [indexSign_of_lt hlt, indexSign_of_gt hlt]
  · subst heq
    unfold indexSign
    rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a), neg_zero]
  · rw [indexSign_of_gt hgt, indexSign_of_lt hgt]
    ring

private theorem distinct_of_card_four {i j l m : Fin n}
    (h : ({i, j, l, m} : Finset (Fin n)).card = 4) :
    i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hs⟩ := Finset.card_eq_four.mp h
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hs
  grind

private theorem card_four_of_distinct {i j l m : Fin n}
    (h01 : i ≠ j) (h02 : i ≠ l) (h03 : i ≠ m)
    (h12 : j ≠ l) (h13 : j ≠ m) (h23 : l ≠ m) :
    ({i, j, l, m} : Finset (Fin n)).card = 4 :=
  Finset.card_eq_four.mpr ⟨i, j, l, m, h01, h02, h03, h12, h13, h23, rfl⟩

private def alternatingTuple (A : Fin n → Fin n → Fin n → Fin n → ℝ)
    (u : Fin 4 → Fin n) : ℝ :=
  A (u 0) (u 1) (u 2) (u 3)

private theorem alternatingTuple_mk (A : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j l m : Fin n) :
    alternatingTuple A ![i, j, l, m] = A i j l m := by
  simp [alternatingTuple]

private theorem alternatingTuple_swap01
    {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j l m, A i j l m = -A j i l m) (u : Fin 4 → Fin n) :
    alternatingTuple A (u ∘ Equiv.swap (0 : Fin 4) 1)
      = - alternatingTuple A u := by
  unfold alternatingTuple
  have e0 : (u ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4)) 0 = u 1 := by simp
  have e1 : (u ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4)) 1 = u 0 := by simp
  have e2 : (u ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4)) 2 = u 2 := by
    rw [Function.comp_apply]; congr 1
  have e3 : (u ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4)) 3 = u 3 := by
    rw [Function.comp_apply]; congr 1
  rw [e0, e1, e2, e3]
  exact h1 (u 1) (u 0) (u 2) (u 3)

private theorem alternatingTuple_swap12
    {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h2 : ∀ i j l m, A i j l m = -A i l j m) (u : Fin 4 → Fin n) :
    alternatingTuple A (u ∘ Equiv.swap (1 : Fin 4) 2)
      = - alternatingTuple A u := by
  unfold alternatingTuple
  have e0 : (u ∘ Equiv.swap (1 : Fin 4) (2 : Fin 4)) 0 = u 0 := by
    rw [Function.comp_apply]; congr 1
  have e1 : (u ∘ Equiv.swap (1 : Fin 4) (2 : Fin 4)) 1 = u 2 := by simp
  have e2 : (u ∘ Equiv.swap (1 : Fin 4) (2 : Fin 4)) 2 = u 1 := by simp
  have e3 : (u ∘ Equiv.swap (1 : Fin 4) (2 : Fin 4)) 3 = u 3 := by
    rw [Function.comp_apply]; congr 1
  rw [e0, e1, e2, e3]
  exact h2 (u 0) (u 2) (u 1) (u 3)

private theorem alternatingTuple_swap23
    {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h3 : ∀ i j l m, A i j l m = -A i j m l) (u : Fin 4 → Fin n) :
    alternatingTuple A (u ∘ Equiv.swap (2 : Fin 4) 3)
      = - alternatingTuple A u := by
  unfold alternatingTuple
  have e0 : (u ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4)) 0 = u 0 := by
    rw [Function.comp_apply]; congr 1
  have e1 : (u ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4)) 1 = u 1 := by
    rw [Function.comp_apply]; congr 1
  have e2 : (u ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4)) 2 = u 3 := by simp
  have e3 : (u ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4)) 3 = u 2 := by simp
  rw [e0, e1, e2, e3]
  exact h3 (u 0) (u 1) (u 3) (u 2)

private theorem alternatingTuple_swap
    {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j l m, A i j l m = -A j i l m)
    (h2 : ∀ i j l m, A i j l m = -A i l j m)
    (h3 : ∀ i j l m, A i j l m = -A i j m l)
    (u : Fin 4 → Fin n) (p q : Fin 4) (hpq : p ≠ q) :
    alternatingTuple A (u ∘ Equiv.swap p q)
      = - alternatingTuple A u := by
  have key02 : ∀ w : Fin 4 → Fin n,
      alternatingTuple A (w ∘ Equiv.swap (0 : Fin 4) 2)
        = - alternatingTuple A w := by
    intro w
    have hid : Equiv.swap (0 : Fin 4) 2
        = Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2
          * Equiv.swap (0 : Fin 4) 1 := by
      ext x; fin_cases x <;> rfl
    rw [hid]
    simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    rw [alternatingTuple_swap01 h1, alternatingTuple_swap12 h2,
      alternatingTuple_swap01 h1]
    simp
  have key13 : ∀ w : Fin 4 → Fin n,
      alternatingTuple A (w ∘ Equiv.swap (1 : Fin 4) 3)
        = - alternatingTuple A w := by
    intro w
    have hid : Equiv.swap (1 : Fin 4) 3
        = Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3
          * Equiv.swap (1 : Fin 4) 2 := by
      ext x; fin_cases x <;> rfl
    rw [hid]
    simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    rw [alternatingTuple_swap12 h2, alternatingTuple_swap23 h3,
      alternatingTuple_swap12 h2]
    simp
  have key03 : ∀ w : Fin 4 → Fin n,
      alternatingTuple A (w ∘ Equiv.swap (0 : Fin 4) 3)
        = - alternatingTuple A w := by
    intro w
    have hid : Equiv.swap (0 : Fin 4) 3
        = Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3
          * Equiv.swap (0 : Fin 4) 1 := by
      ext x; fin_cases x <;> rfl
    rw [hid]
    simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    rw [alternatingTuple_swap01 h1, key13, alternatingTuple_swap01 h1]
    simp
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact alternatingTuple_swap01 h1 u
  · exact key02 u
  · exact key03 u
  · have h := alternatingTuple_swap01 h1 u
    rwa [Equiv.swap_comm] at h
  · exact absurd rfl hpq
  · exact alternatingTuple_swap12 h2 u
  · exact key13 u
  · have h := key02 u
    rwa [Equiv.swap_comm] at h
  · have h := alternatingTuple_swap12 h2 u
    rwa [Equiv.swap_comm] at h
  · exact absurd rfl hpq
  · exact alternatingTuple_swap23 h3 u
  · have h := key03 u
    rwa [Equiv.swap_comm] at h
  · have h := key13 u
    rwa [Equiv.swap_comm] at h
  · have h := alternatingTuple_swap23 h3 u
    rwa [Equiv.swap_comm] at h
  · exact absurd rfl hpq

private theorem alternatingTuple_perm
    {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j l m, A i j l m = -A j i l m)
    (h2 : ∀ i j l m, A i j l m = -A i l j m)
    (h3 : ∀ i j l m, A i j l m = -A i j m l)
    (u : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    alternatingTuple A (u ∘ σ) = ((σ.sign : ℤ) : ℝ) * alternatingTuple A u := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f x y hxy ih =>
    have hcomp : u ∘ ⇑(f * Equiv.swap x y) = (u ∘ f) ∘ Equiv.swap x y := by
      rw [Equiv.Perm.coe_mul, Function.comp_assoc]
    rw [hcomp, alternatingTuple_swap h1 h2 h3 (u ∘ f) x y hxy, ih,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring

private theorem alternating_apply_eq_zero_of_not_distinct
    {A : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j l m, A i j l m = -A j i l m)
    (h2 : ∀ i j l m, A i j l m = -A i l j m)
    (h3 : ∀ i j l m, A i j l m = -A i j m l)
    {i j l m : Fin n}
    (hcard : ¬ ({i, j, l, m} : Finset (Fin n)).card = 4) :
    A i j l m = 0 := by
  by_cases h01 : i = j
  · subst h01
    have h0 := h1 i i l m
    linarith
  · by_cases h02 : i = l
    · subst h02
      have ha := h2 i j i m
      have hb := h1 i i j m
      linarith
    · by_cases h03 : i = m
      · subst h03
        have ha := h1 i j l i
        have hb := h3 j i l i
        have hc := h2 j i i l
        linarith
      · by_cases h12 : j = l
        · subst h12
          have h0 := h2 i j j m
          linarith
        · by_cases h13 : j = m
          · subst h13
            have ha := h3 i j l j
            have hb := h2 i j j l
            linarith
          · by_cases h23 : l = m
            · subst h23
              have h0 := h3 i j l l
              linarith
            · exact absurd
                (card_four_of_distinct h01 h02 h03 h12 h13 h23) hcard

private theorem indexSign_prod_eq_sign (e : Fin 4 → Fin n) (he : StrictMono e)
    (σ : Equiv.Perm (Fin 4)) :
    indexSign (e (σ 0)) (e (σ 1)) * indexSign (e (σ 0)) (e (σ 2))
      * indexSign (e (σ 0)) (e (σ 3)) * indexSign (e (σ 1)) (e (σ 2))
      * indexSign (e (σ 1)) (e (σ 3)) * indexSign (e (σ 2)) (e (σ 3))
      = ((σ.sign : ℤ) : ℝ) := by
  have hfactor : ∀ p q : Fin 4, p ≠ q →
      indexSign (e (σ p)) (e (σ q))
        = ((if σ p < σ q then (1 : ℤ) else -1 : ℤ) : ℝ) := by
    intro p q hpq
    have hne : e (σ p) ≠ e (σ q) := fun hEq =>
      hpq (Equiv.injective σ (he.injective hEq))
    rw [indexSign_apply_of_ne hne]
    by_cases hlt : σ p < σ q
    · rw [ite_eq_left (he.lt_iff_lt.mpr hlt), ite_eq_left hlt]
      norm_num
    · rw [ite_eq_right (fun hh => hlt (he.lt_iff_lt.mp hh)), ite_eq_right hlt]
      norm_num
  have hsign : ((σ.sign : ℤ) : ℝ)
      = ∏ j : Fin 4, ∏ ii ∈ Finset.Iio j,
        ((if σ ii < σ j then (1 : ℤ) else -1 : ℤ) : ℝ) := by
    conv_lhs => rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro ii _
    by_cases hh : σ ii < σ j <;> simp [hh]
  rw [hsign, Fin.prod_univ_four]
  have hI0 : Finset.Iio (0 : Fin 4) = ∅ := by decide
  have hI1 : Finset.Iio (1 : Fin 4) = {0} := by decide
  have hI2 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
  have hI3 : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by decide
  rw [hI0, hI1, hI2, hI3]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)))]
  rw [hfactor 0 1 (by decide), hfactor 0 2 (by decide),
    hfactor 0 3 (by decide), hfactor 1 2 (by decide),
    hfactor 1 3 (by decide), hfactor 2 3 (by decide)]
  ring

private def alternatingTensorOfFun (f : { s : Finset (Fin n) // s.card = 4 } → ℝ)
    (i j l m : Fin n) : ℝ :=
  if h : ({i, j, l, m} : Finset (Fin n)).card = 4 then
    indexSign i j * indexSign i l * indexSign i m
      * indexSign j l * indexSign j m * indexSign l m
      * f ⟨{i, j, l, m}, h⟩
  else 0

private theorem alternatingTensorOfFun_swap_fst
    (f : { s : Finset (Fin n) // s.card = 4 } → ℝ) (i j l m : Fin n) :
    alternatingTensorOfFun f i j l m
      = - alternatingTensorOfFun f j i l m := by
  have hset : ({j, i, l, m} : Finset (Fin n)) = {i, j, l, m} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hcard : ({i, j, l, m} : Finset (Fin n)).card = 4
  · have hcard' : ({j, i, l, m} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact hcard
    have hsub : (⟨{j, i, l, m}, hcard'⟩ : { s : Finset (Fin n) // s.card = 4 })
        = ⟨{i, j, l, m}, hcard⟩ := Subtype.ext hset
    unfold alternatingTensorOfFun
    rw [dite_eq_left hcard, dite_eq_left hcard', hsub, indexSign_swap]
    ring
  · have hcard' : ¬ ({j, i, l, m} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact hcard
    unfold alternatingTensorOfFun
    rw [dite_eq_right hcard, dite_eq_right hcard', neg_zero]

private theorem alternatingTensorOfFun_swap_mid
    (f : { s : Finset (Fin n) // s.card = 4 } → ℝ) (i j l m : Fin n) :
    alternatingTensorOfFun f i j l m
      = - alternatingTensorOfFun f i l j m := by
  have hset : ({i, l, j, m} : Finset (Fin n)) = {i, j, l, m} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hcard : ({i, j, l, m} : Finset (Fin n)).card = 4
  · have hcard' : ({i, l, j, m} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact hcard
    have hsub : (⟨{i, l, j, m}, hcard'⟩ : { s : Finset (Fin n) // s.card = 4 })
        = ⟨{i, j, l, m}, hcard⟩ := Subtype.ext hset
    unfold alternatingTensorOfFun
    rw [dite_eq_left hcard, dite_eq_left hcard', hsub, indexSign_swap j l]
    ring
  · have hcard' : ¬ ({i, l, j, m} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact hcard
    unfold alternatingTensorOfFun
    rw [dite_eq_right hcard, dite_eq_right hcard', neg_zero]

private theorem alternatingTensorOfFun_swap_snd
    (f : { s : Finset (Fin n) // s.card = 4 } → ℝ) (i j l m : Fin n) :
    alternatingTensorOfFun f i j l m
      = - alternatingTensorOfFun f i j m l := by
  have hset : ({i, j, m, l} : Finset (Fin n)) = {i, j, l, m} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hcard : ({i, j, l, m} : Finset (Fin n)).card = 4
  · have hcard' : ({i, j, m, l} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact hcard
    have hsub : (⟨{i, j, m, l}, hcard'⟩ : { s : Finset (Fin n) // s.card = 4 })
        = ⟨{i, j, l, m}, hcard⟩ := Subtype.ext hset
    unfold alternatingTensorOfFun
    rw [dite_eq_left hcard, dite_eq_left hcard', hsub, indexSign_swap l m]
    ring
  · have hcard' : ¬ ({i, j, m, l} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact hcard
    unfold alternatingTensorOfFun
    rw [dite_eq_right hcard, dite_eq_right hcard', neg_zero]

private noncomputable def alternatingEquiv (n : ℕ) :
    alternatingComponentSubmodule n ≃ₗ[ℝ]
      ({ s : Finset (Fin n) // s.card = 4 } → ℝ) where
  toFun := fun A s =>
    alternatingTuple A.1 (s.1.orderEmbOfFin s.2)
  map_add' := by
    intro A B
    funext s
    rfl
  map_smul' := by
    intro c A
    funext s
    rfl
  invFun := fun f => ⟨alternatingTensorOfFun f, by
    exact ⟨fun i j l m => alternatingTensorOfFun_swap_fst f i j l m,
      fun i j l m => alternatingTensorOfFun_swap_mid f i j l m,
      fun i j l m => alternatingTensorOfFun_swap_snd f i j l m⟩⟩
  left_inv := by
    intro A
    obtain ⟨h1, h2, h3⟩ : (∀ i j l m, A.1 i j l m = - A.1 j i l m) ∧
        (∀ i j l m, A.1 i j l m = - A.1 i l j m) ∧
        (∀ i j l m, A.1 i j l m = - A.1 i j m l) := A.2
    apply Subtype.ext
    funext i j l m
    change alternatingTensorOfFun
        (fun s => alternatingTuple A.1 (s.1.orderEmbOfFin s.2)) i j l m
      = A.1 i j l m
    by_cases hcard : ({i, j, l, m} : Finset (Fin n)).card = 4
    · have hdist := distinct_of_card_four hcard
      set e := ({i, j, l, m} : Finset (Fin n)).orderEmbOfFin hcard with he
      have he_mono : StrictMono e := e.strictMono
      have hinj : Function.Injective ![i, j, l, m] := by
        intro a b hab
        have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        have ha : a ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ a
        have hb : b ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ b
        rw [huniv] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hdist
        rcases ha with rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three] at hab ⊢ <;>
          first | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
      have hmem : ∀ k : Fin 4, ![i, j, l, m] k
          ∈ ({i, j, l, m} : Finset (Fin n)) := by
        intro k
        have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        have hk : k ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ k
        rw [huniv] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp
      set eu : Fin 4 ≃ { x // x ∈ ({i, j, l, m} : Finset (Fin n)) } :=
        Equiv.ofBijective (fun k => ⟨![i, j, l, m] k, hmem k⟩) (by
          constructor
          · intro a b hab
            exact hinj (congrArg Subtype.val hab)
          · intro y
            have hy : y.1 ∈ ({i, j, l, m} : Finset (Fin n)) := y.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h | h
            · exact ⟨0, Subtype.ext (by simp [h])⟩
            · exact ⟨1, Subtype.ext (by simp [h])⟩
            · exact ⟨2, Subtype.ext (by simp [h])⟩
            · exact ⟨3, Subtype.ext (by simp [h])⟩)
      set ee : Fin 4 ≃ { x // x ∈ ({i, j, l, m} : Finset (Fin n)) } :=
        Equiv.ofBijective (fun k => ⟨e k, Finset.orderEmbOfFin_mem _ _ _⟩) (by
          constructor
          · intro a b hab
            exact he_mono.injective (congrArg Subtype.val hab)
          · intro y
            have hy : y.1 ∈ Set.range e := by
              rw [he, Finset.range_orderEmbOfFin]
              exact Finset.mem_coe.mpr y.2
            obtain ⟨k, hk⟩ := hy
            exact ⟨k, Subtype.ext hk⟩)
      set σ : Equiv.Perm (Fin 4) := eu.trans ee.symm with hσ
      have hkey : ∀ k : Fin 4, e (σ k) = ![i, j, l, m] k := by
        intro k
        have hk : ee (σ k) = eu k := by
          simp only [hσ, Equiv.trans_apply, Equiv.apply_symm_apply]
        have h2 := congrArg Subtype.val hk
        exact h2
      have hu_eq : ![i, j, l, m] = e ∘ σ := by
        funext k
        rw [Function.comp_apply, hkey k]
      unfold alternatingTensorOfFun
      rw [dite_eq_left hcard]
      change indexSign i j * indexSign i l * indexSign i m
          * indexSign j l * indexSign j m * indexSign l m
          * alternatingTuple A.1 (({i, j, l, m} : Finset (Fin n)).orderEmbOfFin hcard)
        = A.1 i j l m
      rw [← alternatingTuple_mk A.1 i j l m, hu_eq,
        alternatingTuple_perm h1 h2 h3]
      have hsgn : indexSign i j * indexSign i l * indexSign i m
            * indexSign j l * indexSign j m * indexSign l m
          = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
        have hprod := indexSign_prod_eq_sign e he_mono σ
        have e0 : e (σ 0) = i := by rw [hkey]; simp
        have e1 : e (σ 1) = j := by rw [hkey]; simp
        have e2 : e (σ 2) = l := by rw [hkey]; simp
        have e3 : e (σ 3) = m := by rw [hkey]; simp
        rw [e0, e1, e2, e3] at hprod
        exact hprod
      rw [hsgn]
    · unfold alternatingTensorOfFun
      rw [dite_eq_right hcard]
      exact (alternating_apply_eq_zero_of_not_distinct h1 h2 h3 hcard).symm
  right_inv := by
    intro f
    funext s
    change alternatingTuple (alternatingTensorOfFun f) (s.1.orderEmbOfFin s.2)
      = f s
    set e := s.1.orderEmbOfFin s.2 with he
    have he_mono : StrictMono e := e.strictMono
    have hset : ({e 0, e 1, e 2, e 3} : Finset (Fin n)) = s.1 := by
      have himg : Finset.image e Finset.univ = s.1 :=
        Finset.image_orderEmbOfFin_univ _ s.2
      have himg2 : Finset.image e Finset.univ = {e 0, e 1, e 2, e 3} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk⟩
          fin_cases k <;> first
            | exact Or.inl hk.symm
            | exact Or.inr (Or.inl hk.symm)
            | exact Or.inr (Or.inr (Or.inl hk.symm))
            | exact Or.inr (Or.inr (Or.inr hk.symm))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      rw [← himg, himg2]
    have hcard : ({e 0, e 1, e 2, e 3} : Finset (Fin n)).card = 4 := by
      rw [hset]; exact s.2
    have hsub : (⟨{e 0, e 1, e 2, e 3}, hcard⟩ :
        { t : Finset (Fin n) // t.card = 4 }) = s := Subtype.ext hset
    unfold alternatingTuple alternatingTensorOfFun
    rw [dite_eq_left hcard, hsub]
    have g01 : e 0 < e 1 := he_mono (by decide)
    have g02 : e 0 < e 2 := he_mono (by decide)
    have g03 : e 0 < e 3 := he_mono (by decide)
    have g12 : e 1 < e 2 := he_mono (by decide)
    have g13 : e 1 < e 3 := he_mono (by decide)
    have g23 : e 2 < e 3 := he_mono (by decide)
    rw [indexSign_of_lt g01, indexSign_of_lt g02, indexSign_of_lt g03,
      indexSign_of_lt g12, indexSign_of_lt g13, indexSign_of_lt g23]
    simp

private theorem alternatingComponentSubmodule_finrank :
    Module.finrank ℝ (alternatingComponentSubmodule n)
      = Nat.choose n 4 := by
  have h1 : Module.finrank ℝ (alternatingComponentSubmodule n)
      = Module.finrank ℝ ({ s : Finset (Fin n) // s.card = 4 } → ℝ) :=
    LinearEquiv.finrank_eq (alternatingEquiv n)
  have h2 : Module.finrank ℝ ({ s : Finset (Fin n) // s.card = 4 } → ℝ)
      = Fintype.card { s : Finset (Fin n) // s.card = 4 } :=
    Module.finrank_pi ℝ
  rw [h1, h2, fintype_card_finset_card_subtype]

/-! ### The cyclic Bianchi sum

It maps the pair-symmetric arrays onto the alternating ones, with kernel the curvature arrays. -/

private noncomputable def bianchiMap (n : ℕ) :
    pairSymmetricSubmodule n →ₗ[ℝ] alternatingComponentSubmodule n where
  toFun := fun T => ⟨fun i j l m =>
    T.1 i j l m + T.1 j l i m + T.1 l i j m, by
    obtain ⟨h1, h2, h3⟩ : (∀ i j l m, T.1 i j l m = - T.1 j i l m) ∧
        (∀ i j l m, T.1 i j l m = - T.1 i j m l) ∧
        (∀ i j l m, T.1 i j l m = T.1 l m i j) := T.2
    refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_⟩
    · have a := h1 i j l m
      have b := h1 l i j m
      have c := h1 j l i m
      change T.1 i j l m + T.1 j l i m + T.1 l i j m
        = - (T.1 j i l m + T.1 i l j m + T.1 l j i m)
      linarith
    · have a := h1 i j l m
      have b := h1 l i j m
      have c := h1 j l i m
      change T.1 i j l m + T.1 j l i m + T.1 l i j m
        = - (T.1 i l j m + T.1 l j i m + T.1 j i l m)
      linarith
    · have a := h2 i j l m
      have b1 := h2 j m i l
      have b2 := h3 j m l i
      have c1 := h3 m i j l
      have c2 := h2 j l m i
      change T.1 i j l m + T.1 j l i m + T.1 l i j m
        = - (T.1 i j m l + T.1 j m i l + T.1 m i j l)
      linarith⟩
  map_add' := by
    intro T U
    apply Subtype.ext
    funext i j l m
    change (T.1 i j l m + U.1 i j l m) + (T.1 j l i m + U.1 j l i m)
          + (T.1 l i j m + U.1 l i j m)
        = (T.1 i j l m + T.1 j l i m + T.1 l i j m)
          + (U.1 i j l m + U.1 j l i m + U.1 l i j m)
    ring
  map_smul' := by
    intro c T
    apply Subtype.ext
    funext i j l m
    change c • T.1 i j l m + c • T.1 j l i m + c • T.1 l i j m
        = c • (T.1 i j l m + T.1 j l i m + T.1 l i j m)
    simp only [smul_eq_mul]
    ring

private theorem bianchiMap_apply (T : pairSymmetricSubmodule n) (i j l m : Fin n) :
    (bianchiMap n T).1 i j l m
      = T.1 i j l m + T.1 j l i m + T.1 l i j m :=
  rfl

private theorem bianchiMap_surjective :
    Function.Surjective (bianchiMap n) := by
  intro A
  obtain ⟨h1, h2, h3⟩ : (∀ i j l m, A.1 i j l m = - A.1 j i l m) ∧
      (∀ i j l m, A.1 i j l m = - A.1 i l j m) ∧
      (∀ i j l m, A.1 i j l m = - A.1 i j m l) := A.2
  have hpair : ∀ i j l m, A.1 i j l m = A.1 l m i j := by
    intro i j l m
    have a := h2 i j l m
    have b := h1 i l j m
    have c := h2 l i j m
    have d := h3 l j i m
    have e := h2 l j m i
    have f := h3 l m j i
    linarith
  have hT'mem : (fun i j l m => (1 / 3) * A.1 i j l m)
        ∈ pairSymmetricSubmodule n := by
    refine ⟨fun i j l m => ?_, fun i j l m => ?_, fun i j l m => ?_⟩
    · have a := h1 i j l m
      change (1 / 3) * A.1 i j l m = - ((1 / 3) * A.1 j i l m)
      linarith
    · have a := h3 i j l m
      change (1 / 3) * A.1 i j l m = - ((1 / 3) * A.1 i j m l)
      linarith
    · have a := hpair i j l m
      change (1 / 3) * A.1 i j l m = (1 / 3) * A.1 l m i j
      linarith
  refine ⟨⟨fun i j l m => (1 / 3) * A.1 i j l m, hT'mem⟩, ?_⟩
  apply Subtype.ext
  funext i j l m
  have ha : A.1 j l i m = A.1 i j l m := by
    have a := h1 i j l m
    have b := h2 j i l m
    linarith
  have hb : A.1 l i j m = A.1 i j l m := by
    have a := h2 i j l m
    have b := h1 l i j m
    linarith
  change (bianchiMap n ⟨fun i j l m => (1 / 3) * A.1 i j l m, hT'mem⟩).1 i j l m
      = A.1 i j l m
  rw [bianchiMap_apply]
  change (1 / 3) * A.1 i j l m + (1 / 3) * A.1 j l i m
        + (1 / 3) * A.1 l i j m
      = A.1 i j l m
  rw [ha, hb]
  ring

private noncomputable def bianchiKerEquiv (n : ℕ) :
    (bianchiMap n).ker ≃ₗ[ℝ] curvatureComponentSubmodule n where
  toFun := fun T => ⟨T.1.1, by
    refine (isCurvatureComponent_iff).mpr ⟨T.1.2, fun i j l m => ?_⟩
    have h0 : bianchiMap n T.1 = 0 := LinearMap.mem_ker.mp T.2
    have h0f : (bianchiMap n T.1).1 = 0 := congrArg Subtype.val h0
    have hc := congrFun (congrFun (congrFun (congrFun h0f i) j) l) m
    rw [bianchiMap_apply] at hc
    exact hc⟩
  map_add' := fun x y => rfl
  map_smul' := fun c x => rfl
  invFun := fun T => ⟨⟨T.1, (isCurvatureComponent_iff.mp T.2).1⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext i j l m
    change T.1 i j l m + T.1 j l i m + T.1 l i j m = 0
    exact (isCurvatureComponent_iff.mp T.2).2 i j l m⟩
  left_inv := fun T => rfl
  right_inv := fun T => rfl

private theorem choose_two_real (k : ℕ) :
    ((Nat.choose k 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 :=
  Nat.cast_choose_two ℝ k

private theorem choose_four_real :
    ((Nat.choose n 4 : ℕ) : ℝ)
      = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

private theorem finrank_curvatureComponentSubmodule :
    (Module.finrank ℝ (curvatureComponentSubmodule n) : ℝ) =
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 := by
  have hW := pairSymmetricSubmodule_finrank (n := n)
  have hA := alternatingComponentSubmodule_finrank (n := n)
  have hker : Module.finrank ℝ (bianchiMap n).ker
      = Module.finrank ℝ (curvatureComponentSubmodule n) :=
    LinearEquiv.finrank_eq (bianchiKerEquiv n)
  have hsurj : (bianchiMap n).range = ⊤ :=
    LinearMap.range_eq_top.mpr bianchiMap_surjective
  have hrange : Module.finrank ℝ (bianchiMap n).range = Nat.choose n 4 := by
    rw [hsurj]
    have htop : Module.finrank ℝ
          ↥(⊤ : Submodule ℝ (alternatingComponentSubmodule n))
        = Module.finrank ℝ (alternatingComponentSubmodule n) :=
      LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℝ) (M := alternatingComponentSubmodule n))
    rw [htop, hA]
  have hRN := LinearMap.finrank_range_add_finrank_ker (bianchiMap n)
  rw [hrange, hker, hW] at hRN
  have hle : Nat.choose n 4 ≤ Nat.choose (Nat.choose n 2 + 1) 2 := by omega
  have hfin : (Module.finrank ℝ (curvatureComponentSubmodule n) : ℝ)
      = ((Nat.choose (Nat.choose n 2 + 1) 2 : ℕ) : ℝ)
        - ((Nat.choose n 4 : ℕ) : ℝ) := by
    have hnat : Module.finrank ℝ (curvatureComponentSubmodule n)
        = Nat.choose (Nat.choose n 2 + 1) 2 - Nat.choose n 4 := by omega
    rw [hnat, Nat.cast_sub hle]
  rw [hfin, choose_four_real]
  have e1 : ((Nat.choose (Nat.choose n 2 + 1) 2 : ℕ) : ℝ)
      = ((n : ℝ) * ((n : ℝ) - 1) / 2 + 1)
        * ((n : ℝ) * ((n : ℝ) - 1) / 2) / 2 := by
    rw [choose_two_real (Nat.choose n 2 + 1)]
    push_cast
    rw [choose_two_real n]
    ring
  rw [e1]
  ring

end Components

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The algebraic curvature tensors on a real inner product space `V`, as a subspace of the space
of 4-linear forms on `V`. -/
def submodule : Submodule ℝ (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  carrier := {R | IsAlgebraicCurvatureTensor R}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    fun _ _ _ _ ↦ by simp⟩
  smul_mem' c _ h := h.smul c

variable {V}

@[simp]
theorem mem_submodule {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} :
    R ∈ submodule V ↔ IsAlgebraicCurvatureTensor R :=
  Iff.rfl

section Coordinates

variable {ι : Type*}

/-- The components `R (b i) (b j) (b k) (b l)` of a 4-linear form in a basis `b`. -/
private noncomputable def coordEquiv (b : Module.Basis ι ℝ V) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (ι → ι → ι → ι → ℝ) :=
  (b.constr ℝ).symm ≪≫ₗ LinearEquiv.piCongrRight fun _ ↦ (b.constr ℝ).symm ≪≫ₗ
    LinearEquiv.piCongrRight fun _ ↦ (b.constr ℝ).symm ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ (b.constr ℝ).symm

private theorem coordEquiv_apply (b : Module.Basis ι ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (i j k l : ι) :
    coordEquiv b R i j k l = R (b i) (b j) (b k) (b l) := by
  simp [coordEquiv]

/-- Two 4-linear forms agreeing on all tuples of basis vectors are equal. -/
private theorem ext_basis (b : Module.Basis ι ℝ V) {F G : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h : ∀ i j k l, F (b i) (b j) (b k) (b l) = G (b i) (b j) (b k) (b l)) : F = G :=
  b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ h i j k l

/-- Swapping the first two arguments of a 4-linear form. -/
private def swap₁₂ (S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  S.flip

/-- Swapping the second and third arguments of a 4-linear form. -/
private def swap₂₃ (S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.lflip.toLinearMap ∘ₗ S

/-- Swapping the last two arguments of a 4-linear form. -/
private def swap₃₄ (S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  S.compr₂ LinearMap.lflip.toLinearMap

/-- A 4-linear form is an algebraic curvature tensor exactly when its components in a basis
satisfy the four identities. -/
private theorem isAlgebraicCurvatureTensor_iff_coord (b : Module.Basis ι ℝ V)
    {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} :
    IsAlgebraicCurvatureTensor R ↔
      (∀ i j k l, R (b i) (b j) (b k) (b l) = -R (b j) (b i) (b k) (b l)) ∧
      (∀ i j k l, R (b i) (b j) (b k) (b l) = -R (b i) (b j) (b l) (b k)) ∧
      (∀ i j k l, R (b i) (b j) (b k) (b l) = R (b k) (b l) (b i) (b j)) ∧
      (∀ i j k l, R (b i) (b j) (b k) (b l) + R (b j) (b k) (b i) (b l) +
        R (b k) (b i) (b j) (b l) = 0) := by
  refine ⟨fun h ↦ ⟨fun _ _ _ _ ↦ h.antisymm_left _ _ _ _, fun _ _ _ _ ↦ h.antisymm_right _ _ _ _,
    fun _ _ _ _ ↦ h.pair_symm _ _ _ _, fun _ _ _ _ ↦ h.bianchi _ _ _ _⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ?_⟩
  have e₁ : R + swap₁₂ R = 0 := ext_basis b fun i j k l ↦ by
    simp only [LinearMap.add_apply, LinearMap.zero_apply, swap₁₂, LinearMap.flip_apply]
    linarith [h₁ i j k l]
  have e₂ : R + swap₃₄ R = 0 := ext_basis b fun i j k l ↦ by
    simp only [LinearMap.add_apply, LinearMap.zero_apply]
    change _ + R (b i) (b j) (b l) (b k) = 0
    linarith [h₂ i j k l]
  have e₃ : R = swap₂₃ (swap₃₄ (swap₁₂ (swap₂₃ R))) := ext_basis b fun i j k l ↦ h₃ i j k l
  have e₄ : R + swap₁₂ (swap₂₃ R) + swap₁₂ (swap₂₃ (swap₁₂ (swap₂₃ R))) = 0 :=
    ext_basis b fun i j k l ↦ h₄ i j k l
  refine ⟨fun v w x y ↦ ?_, fun v w x y ↦ ?_, fun v w x y ↦ congr($e₃ v w x y),
    fun v w x y ↦ congr($e₄ v w x y)⟩
  · have := congr($e₁ v w x y)
    simp only [LinearMap.add_apply, LinearMap.zero_apply, swap₁₂, LinearMap.flip_apply] at this
    linarith
  · have := congr($e₂ v w x y)
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
    change _ + R v w y x = 0 at this
    linarith

/-- The algebraic curvature tensors correspond, through their components in a basis indexed by
`Fin n`, to the component arrays satisfying the four identities. -/
private noncomputable def submoduleEquiv {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    submodule V ≃ₗ[ℝ] curvatureComponentSubmodule n :=
  ((coordEquiv b).submoduleMap (submodule V)).trans (LinearEquiv.ofEq _ _ (by
    ext T
    rw [Submodule.mem_map_equiv, mem_submodule, isAlgebraicCurvatureTensor_iff_coord b]
    simp only [← coordEquiv_apply b, LinearEquiv.apply_symm_apply]
    rfl))

end Coordinates

variable [FiniteDimensional ℝ V]

/-- **Dimension of the space of algebraic curvature tensors.** On a real inner product space of
finite dimension `n`, the algebraic curvature tensors form a subspace of dimension
`n² (n² - 1) / 12`, as a real number. -/
theorem finrank_submodule_real :
    (Module.finrank ℝ (submodule V) : ℝ) =
      (Module.finrank ℝ V : ℝ) ^ 2 * ((Module.finrank ℝ V : ℝ) ^ 2 - 1) / 12 := by
  rw [LinearEquiv.finrank_eq (submoduleEquiv (Module.finBasis ℝ V)),
    finrank_curvatureComponentSubmodule]

/-- On a real inner product space of finite dimension `n`, twelve times the dimension of the space
of algebraic curvature tensors is `n² (n² - 1)` (in `ℕ`). -/
theorem finrank_submodule_mul_twelve :
    Module.finrank ℝ (submodule V) * 12 =
      Module.finrank ℝ V ^ 2 * (Module.finrank ℝ V ^ 2 - 1) := by
  have h := finrank_submodule_real (V := V)
  set n := Module.finrank ℝ V
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : (Module.finrank ℝ (submodule V) : ℝ) = 0 := by rw [h, hn]; simp
    simp [hn, Nat.cast_eq_zero.mp this]
  · have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    exact_mod_cast (show ((Module.finrank ℝ (submodule V) * 12 : ℕ) : ℝ) =
      ((n ^ 2 * (n ^ 2 - 1) : ℕ) : ℝ) by push_cast [Nat.cast_sub hn1]; rw [h]; ring)

/-- **Dimension of the space of algebraic curvature tensors.** On a real inner product space of
finite dimension `n`, the algebraic curvature tensors form a subspace of dimension
`n² (n² - 1) / 12` (an exact division in `ℕ`). -/
theorem finrank_submodule :
    Module.finrank ℝ (submodule V) =
      Module.finrank ℝ V ^ 2 * (Module.finrank ℝ V ^ 2 - 1) / 12 := by
  rw [← finrank_submodule_mul_twelve, Nat.mul_div_cancel _ (by norm_num)]

/-- In dimension at most `1`, the space of algebraic curvature tensors is zero-dimensional. -/
theorem finrank_submodule_of_finrank_le_one (hV : Module.finrank ℝ V ≤ 1) :
    Module.finrank ℝ (submodule V) = 0 := by
  rw [finrank_submodule]
  interval_cases (Module.finrank ℝ V) <;> norm_num

/-- In dimension `2`, the algebraic curvature tensors form a line. -/
theorem finrank_submodule_of_finrank_eq_two (hV : Module.finrank ℝ V = 2) :
    Module.finrank ℝ (submodule V) = 1 := by
  rw [finrank_submodule, hV]
  norm_num

/-- In dimension `3`, the algebraic curvature tensors form a space of dimension `6`. -/
theorem finrank_submodule_of_finrank_eq_three (hV : Module.finrank ℝ V = 3) :
    Module.finrank ℝ (submodule V) = 6 := by
  rw [finrank_submodule, hV]
  norm_num

end AlgebraicCurvatureTensor

namespace IsAlgebraicCurvatureTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real inner product space of dimension at most `1`, the only algebraic
curvature tensor is zero: any two vectors are linearly dependent, so all curvature numerators
vanish. -/
theorem eq_zero_of_finrank_le_one {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hR : IsAlgebraicCurvatureTensor R) (hV : Module.finrank ℝ V ≤ 1) : R = 0 :=
  hR.eq_zero_of_forall_apply_eq_zero fun v w ↦ hR.apply_eq_zero_of_not_linearIndependent
    fun h ↦ by simpa using h.fintype_card_le_finrank.trans hV

end IsAlgebraicCurvatureTensor
