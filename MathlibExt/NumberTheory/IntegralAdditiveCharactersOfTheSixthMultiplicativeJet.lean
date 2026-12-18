/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Integral characters of principal units to order six
-/
namespace MultiplicativeJetCharacters
open Finset
private abbrev J :=
  Fin 6

private abbrev V (A : Type*) :=
  J → A

private abbrev M :=
  MvPolynomial J ℤ

private def gh {A : Type*} [CommRing A] (x : V A) : V A :=
  ![(x 0), -(x 0) ^ 2 + 2 * (x 1), (x 0) ^ 3 - 3 * (x 0) * (x 1) + 3 * (x 2),
    -(x 0) ^ 4 + 4 * (x 0) ^ 2 * (x 1) - 4 * (x 0) * (x 2) - 2 * (x 1) ^ 2 + 4 * (x 3),
    (x 0) ^ 5 - 5 * (x 0) ^ 3 * (x 1) + 5 * (x 0) ^ 2 * (x 2) + 5 * (x 0) * (x 1) ^ 2 -
          5 * (x 0) * (x 3) -
        5 * (x 1) * (x 2) +
      5 * (x 4),
    -(x 0) ^ 6 + 6 * (x 0) ^ 4 * (x 1) - 6 * (x 0) ^ 3 * (x 2) -
                    9 * (x 0) ^ 2 * (x 1) ^ 2 +
                  6 * (x 0) ^ 2 * (x 3) +
                12 * (x 0) * (x 1) * (x 2) -
              6 * (x 0) * (x 4) +
            2 * (x 1) ^ 3 -
          6 * (x 1) * (x 3) -
        3 * (x 2) ^ 2 +
      6 * (x 5)]

private def law {A : Type*} [CommRing A] (x y : V A) : V A :=
  ![x 0 + y 0, x 1 + y 1 + x 0 * y 0, x 2 + y 2 + x 0 * y 1 + x 1 * y 0,
    x 3 + y 3 + x 0 * y 2 + x 1 * y 1 + x 2 * y 0,
    x 4 + y 4 + x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0,
    x 5 + y 5 + x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0]

private lemma addG {A : Type*} [CommRing A] (x y : V A) : gh (law x y) = gh x + gh y := by
  funext i; fin_cases i <;> simp [law, gh] <;> ring

private def character (p : M) : Prop :=
  ∀ x y : V ℤ,
    MvPolynomial.eval (law x y) p = MvPolynomial.eval x p + MvPolynomial.eval y p

private noncomputable def rational (p : M) : MvPolynomial J ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) p

private noncomputable def ghost : J → M :=
  gh MvPolynomial.X

private lemma evGh {A : Type*} [CommRing A] (x : V A) (j : J) :
    MvPolynomial.eval₂Hom (Int.castRingHom A) x (ghost j) = gh x j := by
  fin_cases j <;> simp [ghost, gh]

private lemma liftEval {A : Type*} [CommRing A] (x : V A) (p : M) :
    MvPolynomial.eval₂Hom (Int.castRingHom A) x p =
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom A) p) :=
  by rw [MvPolynomial.eval_map]; rfl

private noncomputable def comb (c : V ℤ) : M :=
  ∑ j : J, MvPolynomial.C (c j) * ghost j

private lemma evalComb {A : Type*} [CommRing A] (x : V A) (c : V ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom A) x (comb c) = ∑ j : J, (c j : A) * gh x j := by
  unfold comb; rw [map_sum]; apply sum_congr rfl; intro j _
  rw [map_mul, evGh, MvPolynomial.eval₂Hom_C]; rfl

private lemma combGood (c : V ℤ) : character (comb c) := by
  intro x y
  change
    MvPolynomial.eval₂Hom (Int.castRingHom ℤ) _ _ =
      MvPolynomial.eval₂Hom (Int.castRingHom ℤ) _ _ +
        MvPolynomial.eval₂Hom (Int.castRingHom ℤ) _ _
  simp only [evalComb, addG, Pi.add_apply, mul_add, sum_add_distrib, Int.cast_id]

private def rationalLaw (p : M) : Prop :=
  ∀ x y : V ℚ,
    MvPolynomial.eval (law x y) (rational p) =
      MvPolynomial.eval x (rational p) + MvPolynomial.eval y (rational p)

private lemma extendLaw (p : M) (h : character p) : rationalLaw p := by
  let u : V (MvPolynomial (J ⊕ J) ℤ) := fun i => MvPolynomial.X (Sum.inl i)
  let v : V (MvPolynomial (J ⊕ J) ℤ) := fun i => MvPolynomial.X (Sum.inr i)
  let sub (x : V (MvPolynomial (J ⊕ J) ℤ)) := MvPolynomial.eval₂Hom MvPolynomial.C x p
  have go {A : Type} [CommRing A] (f : MvPolynomial (J ⊕ J) ℤ →+* A)
    (x : V (MvPolynomial (J ⊕ J) ℤ)) :
    f (sub x) = MvPolynomial.eval₂Hom (Int.castRingHom A) (f ∘ x) p := by
    change f (MvPolynomial.eval₂ _ _ p) = _; rw [MvPolynomial.eval₂_comp_left]; congr 2
    exact Subsingleton.elim _ _
  have mapLaw {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x y : V A) :
    f ∘ law x y = law (f ∘ x) (f ∘ y) := by funext j; fin_cases j <;> simp [law]
  have ident : sub (law u v) = sub u + sub v := by
    apply MvPolynomial.funext; intro z
    rw [map_add, go (MvPolynomial.eval z) _, go (MvPolynomial.eval z) _,
      go (MvPolynomial.eval z) _, mapLaw]
    exact h _ _
  intro x y; let z := Sum.elim x y; let f := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) z
  have e := congrArg f ident; rw [map_add, go f _, go f _, go f _, mapLaw] at e
  have e1 : f ∘ u = x := by funext j; simp [f, u, z]
  have e2 : f ∘ v = y := by funext j; simp [f, v, z]
  rw [e1, e2, liftEval, liftEval, liftEval] at e; exact e

private def ung (y : V ℚ) : V ℚ :=
  let u0 : ℚ := (y 0 - (0)) / 1
  let u1 : ℚ := (y 1 - (-u0 ^ 2 + 2 * 0)) / 2
  let u2 : ℚ := (y 2 - (u0 ^ 3 - 3 * u0 * u1 + 3 * 0)) / 3
  let u3 : ℚ := (y 3 - (-u0 ^ 4 + 4 * u0 ^ 2 * u1 - 4 * u0 * u2 - 2 * u1 ^ 2 + 4 * 0)) / 4
  let u4 : ℚ :=
    (y 4 -
        (u0 ^ 5 - 5 * u0 ^ 3 * u1 + 5 * u0 ^ 2 * u2 + 5 * u0 * u1 ^ 2 - 5 * u0 * u3 -
            5 * u1 * u2 +
          5 * 0)) /
      5
  let u5 : ℚ :=
    (y 5 -
        (-u0 ^ 6 + 6 * u0 ^ 4 * u1 - 6 * u0 ^ 3 * u2 - 9 * u0 ^ 2 * u1 ^ 2 +
                      6 * u0 ^ 2 * u3 +
                    12 * u0 * u1 * u2 -
                  6 * u0 * u4 +
                2 * u1 ^ 3 -
              6 * u1 * u3 -
            3 * u2 ^ 2 +
          6 * 0)) /
      6
  ![u0, u1, u2, u3, u4, u5]

private lemma inv (y : V ℚ) : gh (ung y) = y := by
  funext j
  fin_cases j <;> simp [ung, gh] <;> ring

private lemma ginj : Function.Injective (gh (A := ℚ)) := by
  intro x y h; funext j
  have h0 : x 0 = y 0 := by
    have z := congrFun h 0; change (x 0) = (y 0) at z
    linarith only [z]
  have h1 : x 1 = y 1 := by
    have z := congrFun h 1
    change -(x 0) ^ 2 + 2 * (x 1) = -(y 0) ^ 2 + 2 * (y 1) at z; rw [h0] at z
    linarith only [z]
  have h2 : x 2 = y 2 := by
    have z := congrFun h 2
    change
      (x 0) ^ 3 - 3 * (x 0) * (x 1) + 3 * (x 2) =
        (y 0) ^ 3 - 3 * (y 0) * (y 1) + 3 * (y 2) at z
    rw [h0, h1] at z; linarith only [z]
  have h3 : x 3 = y 3 := by
    have z := congrFun h 3
    change
      -(x 0) ^ 4 + 4 * (x 0) ^ 2 * (x 1) - 4 * (x 0) * (x 2) - 2 * (x 1) ^ 2 + 4 * (x 3) =
        -(y 0) ^ 4 + 4 * (y 0) ^ 2 * (y 1) - 4 * (y 0) * (y 2) - 2 * (y 1) ^ 2 +
          4 * (y 3) at z
    rw [h0, h1, h2] at z; linarith only [z]
  have h4 : x 4 = y 4 := by
    have z := congrFun h 4
    change
      (x 0) ^ 5 - 5 * (x 0) ^ 3 * (x 1) + 5 * (x 0) ^ 2 * (x 2) + 5 * (x 0) * (x 1) ^ 2 -
              5 * (x 0) * (x 3) -
            5 * (x 1) * (x 2) +
          5 * (x 4) =
        (y 0) ^ 5 - 5 * (y 0) ^ 3 * (y 1) + 5 * (y 0) ^ 2 * (y 2) +
                5 * (y 0) * (y 1) ^ 2 -
              5 * (y 0) * (y 3) -
            5 * (y 1) * (y 2) +
          5 * (y 4) at z
    rw [h0, h1, h2, h3] at z; linarith only [z]
  have h5 : x 5 = y 5 := by
    have z := congrFun h 5
    change
      -(x 0) ^ 6 + 6 * (x 0) ^ 4 * (x 1) - 6 * (x 0) ^ 3 * (x 2) -
                        9 * (x 0) ^ 2 * (x 1) ^ 2 +
                      6 * (x 0) ^ 2 * (x 3) +
                    12 * (x 0) * (x 1) * (x 2) -
                  6 * (x 0) * (x 4) +
                2 * (x 1) ^ 3 -
              6 * (x 1) * (x 3) -
            3 * (x 2) ^ 2 +
          6 * (x 5) =
        -(y 0) ^ 6 + 6 * (y 0) ^ 4 * (y 1) - 6 * (y 0) ^ 3 * (y 2) -
                        9 * (y 0) ^ 2 * (y 1) ^ 2 +
                      6 * (y 0) ^ 2 * (y 3) +
                    12 * (y 0) * (y 1) * (y 2) -
                  6 * (y 0) * (y 4) +
                2 * (y 1) ^ 3 -
              6 * (y 1) * (y 3) -
            3 * (y 2) ^ 2 +
          6 * (y 5) at z
    rw [h0, h1, h2, h3, h4] at z; linarith only [z]
  fin_cases j <;> assumption

private lemma rationalSpan (p : M) (h : rationalLaw p) :
    ∃ c : V ℚ, ∀ x : V ℚ, MvPolynomial.eval x (rational p) = ∑ j : J, c j * gh x j := by
  let f (u : V ℚ) : ℚ := MvPolynomial.eval (ung u) (rational p)
  have plus (u v : V ℚ) : f (u + v) = f u + f v := by
    have e : ung (u + v) = law (ung u) (ung v) := ginj (by rw [inv, addG, inv, inv])
    unfold f; rw [e, h]
  let F : (V ℚ) →+ ℚ :=
    { toFun := f, map_zero' := by have e := plus 0 0; rw [zero_add] at e; linarith,
      map_add' := plus }
  let l := F; refine ⟨fun j => l (Pi.single j 1), ?_⟩; intro x
  have ux : ung (gh x) = x := ginj (inv _)
  have z : (∑ j : J, (gh x j) • (Pi.single j (1 : ℚ) : V ℚ)) = gh x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change MvPolynomial.eval x (rational p) = _
  calc
    _ = l (gh x) := by change _ = MvPolynomial.eval (ung (gh x)) _; rw [ux]
    _ = _ := by
      conv_lhs => rw [← z, map_sum]
      exact sum_congr rfl (fun j _ => by rw [map_rat_smul, smul_eq_mul, mul_comm])

private noncomputable def axis {A : Type*} [CommRing A] (j : J) (i : J) : Polynomial A :=
  if i = j then Polynomial.X else 0

private noncomputable def slice (j : J) : M →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (axis j)

private noncomputable def qslice (j : J) : MvPolynomial J ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (axis j)

private lemma mappedSlice (j : J) (p : M) :
    qslice j (rational p) = Polynomial.map (Int.castRingHom ℚ) (slice j p) := by
  let f := Polynomial.mapRingHom (Int.castRingHom ℚ)
  change
    MvPolynomial.eval₂ Polynomial.C (axis j) (MvPolynomial.map _ p) =
      f (MvPolynomial.eval₂ (Int.castRingHom _) (axis j) p)
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  have scalar :
    (Polynomial.C : ℚ →+* Polynomial ℚ).comp (Int.castRingHom ℚ) =
      f.comp (Int.castRingHom (Polynomial ℤ)) :=
    Subsingleton.elim _ _
  have ax : (axis j : J → Polynomial ℚ) = f ∘ (axis j : J → Polynomial ℤ) := by
    funext k
    dsimp [Function.comp_def, axis]; split_ifs <;> simp [f]
  rw [scalar, ax]

private lemma idPoly (p : M) (c : V ℚ)
    (hh : ∀ x : V ℚ, MvPolynomial.eval x (rational p) = ∑ j : J, c j * gh x j) :
    rational p = ∑ j : J, MvPolynomial.C (c j) * rational (ghost j) := by
  apply MvPolynomial.funext; intro x; rw [hh, map_sum]; apply sum_congr rfl; intro j _
  rw [map_mul, MvPolynomial.eval_C]
  change _ = _ * MvPolynomial.eval x (MvPolynomial.map _ _); rw [← liftEval, evGh]

private lemma axes (i j : J) :
    (slice 0 (ghost i)).coeff (j.val + 1) = if i = j then (-1 : ℤ) ^ j.val else 0 := by
  change
    (MvPolynomial.eval₂Hom (Int.castRingHom _) (axis 0) (ghost i)).coeff (j.val + 1) = _
  rw [evGh]
  fin_cases i <;> fin_cases j <;>
    norm_num [gh, axis, Polynomial.coeff_X_pow, Polynomial.coeff_X]

private lemma tangent (i j : J) :
    (slice j (ghost i)).coeff 1 = if i = j then (j.val + 1 : ℤ) else 0 := by
  change (MvPolynomial.eval₂Hom (Int.castRingHom _) (axis j) (ghost i)).coeff 1 = _
  rw [evGh]
  fin_cases i <;> fin_cases j <;>
    norm_num [gh, axis, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]

private noncomputable def coord (p : M) (j : J) : ℤ :=
  (-1) ^ j.val * (slice 0 p).coeff (j.val + 1)

private lemma integral (p : M) (c : V ℚ)
    (h : rational p = ∑ i : J, MvPolynomial.C (c i) * rational (ghost i)) (j : J) :
    (coord p j : ℚ) = c j := by
  have z := congrArg (qslice 0) h; rw [map_sum, mappedSlice] at z
  simp only [map_mul, qslice, MvPolynomial.eval₂Hom_C] at z
  have eq (i : J) :
    MvPolynomial.eval₂Hom Polynomial.C (axis 0) (rational (ghost i)) =
      Polynomial.map (Int.castRingHom ℚ) (slice 0 (ghost i)) :=
    mappedSlice ..
  simp only [eq] at z; have d := congrArg (fun q : Polynomial ℚ => q.coeff (j.val + 1)) z
  simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    axes, apply_ite, map_zero, map_pow, map_neg, map_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Int.coe_castRingHom] at d
  unfold coord; push_cast; rw [d]
  calc
    _ = c j * (((-1 : ℚ) ^ 2) ^ j.val) := by rw [← pow_mul, Nat.mul_comm, pow_mul]; ring
    _ = _ := by norm_num

private lemma allChars (p : M) : character p ↔ ∃! c : V ℤ, p = comb c := by
  constructor
  · intro hp; obtain ⟨c, h⟩ := rationalSpan p (extendLaw p hp)
    have hc := integral p c (idPoly p c h)
    refine ⟨coord p, ?_, ?_⟩
    · apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
      apply MvPolynomial.funext; intro x; change MvPolynomial.eval x (rational p) = _
      rw [h, ← liftEval, evalComb]; simp only [hc]
    · intro v e; funext j; apply Int.cast_injective (α := ℚ); symm
      apply integral p (fun k => (v k : ℚ)); apply idPoly; intro x; rw [e]
      change MvPolynomial.eval x (MvPolynomial.map _ _) = _; rw [← liftEval, evalComb]
  · rintro ⟨c, rfl, _⟩; exact combGood c

private lemma differential (c : V ℤ) (j : J) :
    (slice j (comb c)).coeff 1 = (j.val + 1 : ℤ) * c j := by
  unfold comb; rw [map_sum, Polynomial.finsetSum_coeff]; simp only [map_mul]
  have a (v : ℤ) : slice j (MvPolynomial.C v) = Polynomial.C v := by
    change MvPolynomial.eval₂Hom _ _ _ = _; rw [MvPolynomial.eval₂Hom_C]; simp
  simp only [a, Polynomial.coeff_C_mul, tangent, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

private def smithL : Matrix J J ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 1], ![0, 0, -1, 7, 19, -20],
    ![0, 1, -2, 14, 40, -42], ![0, 0, -2, 21, 60, -63], ![0, 0, 0, 15, 48, -50]]

private def smithR : Matrix J J ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 1, -1, 1, 0, 0], ![0, 1, -1, 0, 2, 0],
    ![0, 1, 1, 0, -3, 15], ![0, 1, 6, 0, -18, 84], ![0, 1, 5, 0, -15, 70]]

private lemma reduceMatrix :
    ∃ L R : Matrix J J ℤ,
      IsUnit L ∧
        IsUnit R ∧
          L * Matrix.diagonal (fun i : J => (i.val + 1 : ℤ)) * R =
            Matrix.diagonal (![1, 1, 1, 2, 6, 60] : V ℤ) := by
  refine
    ⟨smithL, smithR,
      ⟨⟨smithL,
          ![![1, 0, 0, 0, 0, 0], ![0, 2, -2, 1, 0, 0], ![0, 3, -3, 0, 1, 0],
            ![0, 4, 4, 0, -2, 1], ![0, 5, 30, 0, -15, 7], ![0, 6, 30, 0, -15, 7]],
          by decide +kernel, by decide +kernel⟩,
        rfl⟩,
      ⟨⟨smithR,
          ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -5, 6], ![0, 0, -3, 28, 95, -120],
            ![0, 1, -3, 28, 100, -126], ![0, 0, -1, 14, 50, -63], ![0, 0, 0, 1, 4, -5]],
          by decide +kernel, by decide +kernel⟩,
        rfl⟩,
      by decide +kernel⟩

private lemma series (x : V ℤ) (j : J) :
    gh x j +
        ∑ k ∈ Finset.range j.val, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (j.val - 1 - k)) =
      (j.val + 1 : ℤ) * x j := by
  fin_cases j
  · change
      gh x 0 +
          (∑ k ∈ Finset.range 0, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (0 - 1 - k))) =
        (1 : ℤ) * x 0
    simp only [Finset.sum_range_zero]
    change gh x 0 + (0) = (1 : ℤ) * x 0; dsimp [gh]; ring
  · change
      gh x 1 +
          (∑ k ∈ Finset.range 1, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (1 - 1 - k))) =
        (2 : ℤ) * x 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change gh x 1 + (0 + x 0 * gh x 0) = (2 : ℤ) * x 1; dsimp [gh]; ring
  · change
      gh x 2 +
          (∑ k ∈ Finset.range 2, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (2 - 1 - k))) =
        (3 : ℤ) * x 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change gh x 2 + (0 + x 0 * gh x 1 + x 1 * gh x 0) = (3 : ℤ) * x 2; dsimp [gh]; ring
  · change
      gh x 3 +
          (∑ k ∈ Finset.range 3, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (3 - 1 - k))) =
        (4 : ℤ) * x 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change gh x 3 + (0 + x 0 * gh x 2 + x 1 * gh x 1 + x 2 * gh x 0) = (4 : ℤ) * x 3
    dsimp [gh]; ring
  · change
      gh x 4 +
          (∑ k ∈ Finset.range 4, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (4 - 1 - k))) =
        (5 : ℤ) * x 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change
      gh x 4 + (0 + x 0 * gh x 3 + x 1 * gh x 2 + x 2 * gh x 1 + x 3 * gh x 0) =
        (5 : ℤ) * x 4
    dsimp [gh]; ring
  · change
      gh x 5 +
          (∑ k ∈ Finset.range 5, x (Fin.ofNat 6 k) * gh x (Fin.ofNat 6 (5 - 1 - k))) =
        (6 : ℤ) * x 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change
      gh x 5 +
          (0 + x 0 * gh x 4 + x 1 * gh x 3 + x 2 * gh x 2 + x 3 * gh x 1 + x 4 * gh x 0) =
        (6 : ℤ) * x 5
    dsimp [gh]; ring

/--
**Integral additive characters of sixth-order principal units.** For a commutative ring $A$,
let $U(A)$ consist of $F(T)=1+x_1T+\cdots+x_6T^6$ under multiplication modulo $T^7$. An
integral polynomial character is a polynomial $P\in\mathbf Z[x_1,\ldots,x_6]$ such that
$P(FG)=P(F)+P(G)$ for all $F,G\in U(\mathbf Z)$. Define polynomials
$g_1,\ldots,g_6\in\mathbf Z[x_1,\ldots,x_6]$ by

$$TF'(T)/F(T)\equiv \sum_{j=1}^6 g_j(F)T^j\pmod{T^7}.$$

Each $g_j$ satisfies $g_j(FG)=g_j(F)+g_j(G)$ for every $A$ and all $F,G\in U(A)$. The integral
polynomial characters are exactly the integer linear combinations $\sum_j c_jg_j$, and the
coefficients $c_j$ are unique. The differential at the identity of $\sum_j c_jg_j$ is
$\sum_j j\,c_j\,dx_j$, so the differentials of the integral characters form the sublattice of
$\bigoplus_{j=1}^6\mathbf Z\,dx_j$ generated by the $j\,dx_j$. The quotient has invariant
factors $1,1,1,2,6,60$.

Source: Alexandru Buium, [Differential algebraic geometry and abc](https://swc-math.github.io/aws/1998/98BuiumLN.pdf#page=8), Lecture 2, pp. 7–8, truncated jets and additive differential characters. The integral character lattice of the principal units is derived here.
-/
public theorem integral_additive_characters_of_the_sixth_multiplicative_jet :
    let V := Fin 6 → ℤ
    let M := MvPolynomial (Fin 6) ℤ
    let mul (x y : V) : V :=
      ![x 0 + y 0, x 1 + y 1 + x 0 * y 0, x 2 + y 2 + x 0 * y 1 + x 1 * y 0,
        x 3 + y 3 + x 0 * y 2 + x 1 * y 1 + x 2 * y 0,
        x 4 + y 4 + x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0,
        x 5 + y 5 + x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0]
    let char (p : M) : Prop :=
      ∀ x y : V,
        MvPolynomial.eval (mul x y) p = MvPolynomial.eval x p + MvPolynomial.eval y p
    let d (p : M) (j : Fin 6) : ℤ :=
      ((MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ))
              (fun i => if i = j then Polynomial.X else 0))
            p).coeff
        1
    ∃ g : Fin 6 → M,
      (∀ x : V,
          ∀ j : Fin 6,
            MvPolynomial.eval x (g j) +
                ∑ k ∈ Finset.range j.val,
                  x (Fin.ofNat 6 k) *
                    MvPolynomial.eval x (g (Fin.ofNat 6 (j.val - 1 - k))) =
              (j.val + 1 : ℤ) * x j) ∧
        (∀ p : M, char p ↔ ∃! c : V, p = ∑ j : Fin 6, MvPolynomial.C (c j) * g j) ∧
          (∀ c : V,
              ∀ j : Fin 6,
                d (∑ i : Fin 6, MvPolynomial.C (c i) * g i) j = (j.val + 1 : ℤ) * c j) ∧
            (∀ (A : Type) [CommRing A],
                ∀ x y : Fin 6 → A,
                  let m : Fin 6 → A :=
                    ![x 0 + y 0, x 1 + y 1 + x 0 * y 0, x 2 + y 2 + x 0 * y 1 + x 1 * y 0,
                      x 3 + y 3 + x 0 * y 2 + x 1 * y 1 + x 2 * y 0,
                      x 4 + y 4 + x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0,
                      x 5 + y 5 + x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 +
                        x 4 * y 0]
                  ∀ j : Fin 6,
                    MvPolynomial.eval₂Hom (Int.castRingHom A) m (g j) =
                      MvPolynomial.eval₂Hom (Int.castRingHom A) x (g j) +
                        MvPolynomial.eval₂Hom (Int.castRingHom A) y (g j)) ∧
              ∃ L R : Matrix (Fin 6) (Fin 6) ℤ,
                IsUnit L ∧
                  IsUnit R ∧
                    L * Matrix.diagonal (fun i : Fin 6 => (i.val + 1 : ℤ)) * R =
                      Matrix.diagonal (![1, 1, 1, 2, 6, 60] : V) := by
  intro V0 M0 m h d; refine ⟨ghost, ?_, allChars, differential, ?_, reduceMatrix⟩
  · intro x j; have v (i : J) : MvPolynomial.eval x (ghost i) = gh x i := evGh x i
    simp only [v]; exact series x j
  · intro A _ x y u j; change MvPolynomial.eval₂Hom _ (law x y) _ = _
    rw [evGh, evGh, evGh, addG]; rfl


end MultiplicativeJetCharacters
