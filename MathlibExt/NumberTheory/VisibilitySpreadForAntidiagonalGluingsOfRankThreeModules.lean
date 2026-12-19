/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Locally trivial one-cocycles in a finite antidiagonal gluing model
-/
namespace AntidiagonalVisibility
open Finset Polynomial
private abbrev J :=
  Fin 3

private abbrev I :=
  Fin 8

private abbrev B :=
  ZMod 2

private abbrev C4 :=
  ZMod 4

private instance instNontrivialC : Nontrivial C4 :=
  ZMod.nontrivial_iff.mpr (by decide)

private noncomputable def modulus (B : Type*) [CommRing B] : B[X] :=
  X ^ 3 + X + 1

private abbrev K :=
  AdjoinRoot (modulus B)

private abbrev R :=
  AdjoinRoot (modulus C4)

private noncomputable def L {B : Type*} [CommRing B] :
    (J → B) →ₗ[B] AdjoinRoot (modulus B) :=
  ∑ j : J, (LinearMap.proj j).smulRight ((AdjoinRoot.root (modulus B)) ^ j.val)

private lemma valL {B : Type*} [CommRing B] (x : J → B) :
    L x =
      ∑ j : J,
        algebraMap B (AdjoinRoot (modulus B)) (x j) *
          AdjoinRoot.root (modulus B) ^ j.val :=
  by simp [L, LinearMap.sum_apply, Algebra.smul_def]

private lemma polyL {B : Type*} [CommRing B] [DecidableEq B] (x : J → B) :
    L x = AdjoinRoot.mk (modulus B) (ofFn 3 x) := by
  rw [valL, ofFn_eq_sum_monomial, map_sum]; apply sum_congr rfl; intro j _
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]; rfl

private lemma mon {B : Type*} [CommRing B] : (modulus B).Monic := by
  unfold modulus
  monicity!

private lemma degree {B : Type*} [CommRing B] [Nontrivial B] :
    (modulus B).natDegree = 3 := by unfold modulus; compute_degree!

private noncomputable def equiv (B : Type*) [CommRing B] [DecidableEq B] [Nontrivial B]
    [Finite B] : (J → B) ≃ₗ[B] AdjoinRoot (modulus B) := by
  let bas := (AdjoinRoot.powerBasis' (mon (B := B))).basis
  have f : Finite (AdjoinRoot (modulus B)) := Finite.of_equiv _ bas.equivFun.toEquiv.symm
  apply LinearEquiv.ofBijective L; apply (Nat.bijective_iff_injective_and_card _).2
  constructor
  · intro x y e; rw [polyL, polyL] at e; apply injective_ofFn 3; apply sub_eq_zero.mp
    by_contra ne; have h := mon.natDegree_le_of_dvd ne (AdjoinRoot.mk_eq_mk.mp e)
    rw [degree] at h; have v := natDegree_sub_le (ofFn 3 x) (ofFn 3 y)
    have u := ofFn_natDegree_lt (by decide : 1 ≤ 3) x
    have w := ofFn_natDegree_lt (by decide : 1 ≤ 3) y; omega
  · have eq := Nat.card_congr bas.equivFun.toEquiv
    change
      Nat.card (AdjoinRoot (modulus B)) =
        Nat.card (Fin ((modulus B).natDegree) → B) at eq
    rw [eq, degree]

private def multV {B : Type*} [CommRing B] (x y : J → B) : J → B :=
  let c := x 1 * y 2 + x 2 * y 1
  let d := x 2 * y 2
  ![x 0 * y 0 - c, x 0 * y 1 + x 1 * y 0 - c - d, x 0 * y 2 + x 1 * y 1 + x 2 * y 0 - d]

private lemma mulV {B : Type*} [CommRing B] (x y : J → B) : L (multV x y) = L x * L y := by
  let a := AdjoinRoot.root (modulus B); let f := AdjoinRoot.of (modulus B)
  have rel : a ^ 3 + a + 1 = 0 := by
    have e := AdjoinRoot.mk_self (f := modulus B)
    change AdjoinRoot.mk (modulus B) (X ^ 3 + X + 1) = 0 at e
    simpa only [map_add, map_pow, map_one, AdjoinRoot.mk_X] using e
  simp [valL, multV, Fin.sum_univ_succ]
  linear_combination
    -(f (x 1) * f (y 2) + f (x 2) * f (y 1) + a * f (x 2) * f (y 2)) * rel

private def bits (x : I) (j : J) : B :=
  if x.val.testBit j.val then 1 else 0

private def key (v : J → B) : I :=
  Fin.ofNat 8 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val)

private lemma both : (∀ x : I, key (bits x) = x) ∧ ∀ v : J → B, bits (key v) = v := by
  decide +kernel

private noncomputable def elt : I ≃ K :=
  ({ toFun := bits, invFun := key, left_inv := both.1, right_inv := both.2 } :
        I ≃ (J → B)).trans
    (equiv B).toEquiv

private def add (x y : I) : I :=
  Fin.ofNat 8 (x.val ^^^ y.val)

private def mult (x y : I) : I :=
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 2, 4, 6, 3, 1, 7, 5],
      ![0, 3, 6, 5, 7, 4, 1, 2], ![0, 4, 3, 7, 6, 2, 5, 1], ![0, 5, 1, 4, 2, 7, 3, 6],
      ![0, 6, 7, 1, 5, 3, 2, 4], ![0, 7, 5, 2, 1, 6, 4, 3]]
    x y

private def sq (x : I) : I :=
  mult x x

private def four (x : I) : I :=
  sq (sq x)

private def zeroV (q : Type*) [Zero q] : J → q := fun _ => 0

private lemma code :
    (∀ x y : I,
        bits (add x y) = bits x + bits y ∧ bits (mult x y) = multV (bits x) (bits y)) ∧
      bits 0 = 0 ∧ (∀ x : I, add x x = 0 ∧ add 0 x = x ∧ mult 0 x = 0 ∧ mult x 1 = x) :=
  by decide +kernel

private lemma addK (x y : I) : elt (add x y) = elt x + elt y := by
  change L (bits (add x y)) = _; rw [(code.1 x y).1, map_add]; rfl

private lemma mulK (x y : I) : elt (mult x y) = elt x * elt y := by
  change L (bits (mult x y)) = _; rw [(code.1 x y).2, mulV]; rfl

private lemma zeroK : elt 0 = 0 := by change L (bits 0) = _; rw [code.2.1, map_zero]

private abbrev E :=
  J → C4

private def lift (z : I) : E := fun j => (bits z j).val

private def τ (z : I) : E :=
  2 • lift z

private def residue (x : E) : I :=
  key (fun j => ZMod.castHom (by decide : 2 ∣ 4) B (x j))

private lemma localFacts :
    (∀ x : E, ∀ g : I, multV (τ g) x = τ (mult g (residue x))) ∧
      (∀ x y : I, τ (add x y) = τ x + τ y) ∧
        (∀ x : I, residue (lift x) = x ∧ residue (τ x) = 0) ∧
          (∀ x y : E, residue (x + y) = add (residue x) (residue y)) ∧
            τ 0 = 0 ∧ Function.Injective τ ∧ (∀ x : E, 2 • x = τ (residue x)) :=
  by decide +kernel

private def action (g : I) (x : E) : E :=
  x + τ (mult g (residue x))

private noncomputable def red : R → K := fun x => elt (residue ((equiv C4).symm x))

private noncomputable def emb : K → R := fun x => equiv C4 (τ (elt.symm x))

private lemma atRed (x : E) : red (equiv C4 x) = elt (residue x) := by
  unfold red
  rw [LinearEquiv.symm_apply_apply]

private lemma atTau (x : I) : emb (elt x) = equiv C4 (τ x) := by
  unfold emb
  rw [Equiv.symm_apply_apply]

private lemma actualAct (g : I) (x : E) :
    equiv C4 (action g x) = (1 + emb (elt g)) * equiv C4 x := by
  rw [atTau, add_mul, one_mul, action, map_add, ← (localFacts.1 x g)]
  change _ + L (multV _ _) = _ + L _ * L _; rw [mulV]

private lemma redRing (x y : R) :
    red (x + y) = red x + red y ∧ red (x * y) = red x * red y := by
  obtain ⟨u, rfl⟩ := (equiv C4).surjective x; obtain ⟨v, rfl⟩ := (equiv C4).surjective y
  rw [← map_add, atRed, atRed, atRed, localFacts.2.2.2.1, addK]; refine ⟨rfl, ?_⟩
  change red (L u * L v) = _; rw [← mulV]; change red (equiv C4 (multV u v)) = _
  rw [atRed, ← mulK]
  exact
    congrArg elt
      ((by decide +kernel : ∀ u v : E, residue (multV u v) = mult (residue u) (residue v))
        u v)

private lemma allLift (x : R) : emb (red x) = 2 * x := by
  obtain ⟨v, rfl⟩ := (equiv C4).surjective x
  rw [atRed, atTau, ← localFacts.2.2.2.2.2.2, map_nsmul, two_nsmul, two_mul]

private lemma redSurj : Function.Surjective red := by
  intro x
  obtain ⟨v, rfl⟩ := elt.surjective x
  exact ⟨equiv C4 (lift v), by rw [atRed, (localFacts.2.2.1 v).1]⟩

private def lin (a b c x : I) : I :=
  add (mult a x) (add (mult b (sq x)) (mult c (four x)))

private abbrev Triple :=
  I × I × I

private def apply (v : Triple) : I → I :=
  lin v.1 v.2.1 v.2.2

private def basis : J → I :=
  ![1, 2, 4]

private def images (v : Triple) : Triple :=
  (apply v 1, apply v 2, apply v 4)

private def inv0 : I → I → Triple :=
  ![![(0, 0, 0), (2, 4, 6), (4, 3, 7), (6, 7, 1), (3, 6, 5), (1, 2, 3), (7, 5, 2),
      (5, 1, 4)],
    ![(4, 6, 2), (6, 2, 4), (0, 5, 5), (2, 1, 3), (7, 0, 7), (5, 4, 1), (3, 3, 0),
      (1, 7, 6)],
    ![(3, 7, 4), (1, 3, 2), (7, 4, 3), (5, 0, 5), (0, 1, 1), (2, 5, 7), (4, 2, 6),
      (6, 6, 0)],
    ![(7, 1, 6), (5, 5, 0), (3, 2, 1), (1, 6, 7), (4, 7, 3), (6, 3, 5), (0, 4, 4),
      (2, 0, 2)],
    ![(6, 5, 3), (4, 1, 5), (2, 6, 4), (0, 2, 2), (5, 3, 6), (7, 7, 0), (1, 0, 1),
      (3, 4, 7)],
    ![(2, 3, 1), (0, 7, 7), (6, 0, 6), (4, 4, 0), (1, 5, 4), (3, 1, 2), (5, 6, 3),
      (7, 2, 5)],
    ![(5, 2, 7), (7, 6, 1), (1, 1, 0), (3, 5, 6), (6, 4, 2), (4, 0, 4), (2, 7, 5),
      (0, 3, 3)],
    ![(1, 4, 5), (3, 0, 3), (5, 7, 2), (7, 3, 4), (2, 2, 0), (0, 6, 6), (6, 1, 7),
      (4, 5, 1)]]

private def inv1 : I → I → Triple :=
  ![![(1, 1, 1), (3, 5, 7), (5, 2, 6), (7, 6, 0), (2, 7, 4), (0, 3, 2), (6, 4, 3),
      (4, 0, 5)],
    ![(5, 7, 3), (7, 3, 5), (1, 4, 4), (3, 0, 2), (6, 1, 6), (4, 5, 0), (2, 2, 1),
      (0, 6, 7)],
    ![(2, 6, 5), (0, 2, 3), (6, 5, 2), (4, 1, 4), (1, 0, 0), (3, 4, 6), (5, 3, 7),
      (7, 7, 1)],
    ![(6, 0, 7), (4, 4, 1), (2, 3, 0), (0, 7, 6), (5, 6, 2), (7, 2, 4), (1, 5, 5),
      (3, 1, 3)],
    ![(7, 4, 2), (5, 0, 4), (3, 7, 5), (1, 3, 3), (4, 2, 7), (6, 6, 1), (0, 1, 0),
      (2, 5, 6)],
    ![(3, 2, 0), (1, 6, 6), (7, 1, 7), (5, 5, 1), (0, 4, 5), (2, 0, 3), (4, 7, 2),
      (6, 3, 4)],
    ![(4, 3, 6), (6, 7, 0), (0, 0, 1), (2, 4, 7), (7, 5, 3), (5, 1, 5), (3, 6, 4),
      (1, 2, 2)],
    ![(0, 5, 4), (2, 1, 2), (4, 6, 3), (6, 2, 5), (3, 3, 1), (1, 7, 7), (7, 0, 6),
      (5, 4, 0)]]

private def inv2 : I → I → Triple :=
  ![![(2, 2, 2), (0, 6, 4), (6, 1, 5), (4, 5, 3), (1, 4, 7), (3, 0, 1), (5, 7, 0),
      (7, 3, 6)],
    ![(6, 4, 0), (4, 0, 6), (2, 7, 7), (0, 3, 1), (5, 2, 5), (7, 6, 3), (1, 1, 2),
      (3, 5, 4)],
    ![(1, 5, 6), (3, 1, 0), (5, 6, 1), (7, 2, 7), (2, 3, 3), (0, 7, 5), (6, 0, 4),
      (4, 4, 2)],
    ![(5, 3, 4), (7, 7, 2), (1, 0, 3), (3, 4, 5), (6, 5, 1), (4, 1, 7), (2, 6, 6),
      (0, 2, 0)],
    ![(4, 7, 1), (6, 3, 7), (0, 4, 6), (2, 0, 0), (7, 1, 4), (5, 5, 2), (3, 2, 3),
      (1, 6, 5)],
    ![(0, 1, 3), (2, 5, 5), (4, 2, 4), (6, 6, 2), (3, 7, 6), (1, 3, 0), (7, 4, 1),
      (5, 0, 7)],
    ![(7, 0, 5), (5, 4, 3), (3, 3, 2), (1, 7, 4), (4, 6, 0), (6, 2, 6), (0, 5, 7),
      (2, 1, 1)],
    ![(3, 6, 7), (1, 2, 1), (7, 5, 0), (5, 1, 6), (0, 0, 2), (2, 4, 4), (4, 3, 5),
      (6, 7, 3)]]

private def inv3 : I → I → Triple :=
  ![![(3, 3, 3), (1, 7, 5), (7, 0, 4), (5, 4, 2), (0, 5, 6), (2, 1, 0), (4, 6, 1),
      (6, 2, 7)],
    ![(7, 5, 1), (5, 1, 7), (3, 6, 6), (1, 2, 0), (4, 3, 4), (6, 7, 2), (0, 0, 3),
      (2, 4, 5)],
    ![(0, 4, 7), (2, 0, 1), (4, 7, 0), (6, 3, 6), (3, 2, 2), (1, 6, 4), (7, 1, 5),
      (5, 5, 3)],
    ![(4, 2, 5), (6, 6, 3), (0, 1, 2), (2, 5, 4), (7, 4, 0), (5, 0, 6), (3, 7, 7),
      (1, 3, 1)],
    ![(5, 6, 0), (7, 2, 6), (1, 5, 7), (3, 1, 1), (6, 0, 5), (4, 4, 3), (2, 3, 2),
      (0, 7, 4)],
    ![(1, 0, 2), (3, 4, 4), (5, 3, 5), (7, 7, 3), (2, 6, 7), (0, 2, 1), (6, 5, 0),
      (4, 1, 6)],
    ![(6, 1, 4), (4, 5, 2), (2, 2, 3), (0, 6, 5), (5, 7, 1), (7, 3, 7), (1, 4, 6),
      (3, 0, 0)],
    ![(2, 7, 6), (0, 3, 0), (6, 4, 1), (4, 0, 7), (1, 1, 3), (3, 5, 5), (5, 2, 4),
      (7, 6, 2)]]

private def inv4 : I → I → Triple :=
  ![![(4, 4, 4), (6, 0, 2), (0, 7, 3), (2, 3, 5), (7, 2, 1), (5, 6, 7), (3, 1, 6),
      (1, 5, 0)],
    ![(0, 2, 6), (2, 6, 0), (4, 1, 1), (6, 5, 7), (3, 4, 3), (1, 0, 5), (7, 7, 4),
      (5, 3, 2)],
    ![(7, 3, 0), (5, 7, 6), (3, 0, 7), (1, 4, 1), (4, 5, 5), (6, 1, 3), (0, 6, 2),
      (2, 2, 4)],
    ![(3, 5, 2), (1, 1, 4), (7, 6, 5), (5, 2, 3), (0, 3, 7), (2, 7, 1), (4, 0, 0),
      (6, 4, 6)],
    ![(2, 1, 7), (0, 5, 1), (6, 2, 0), (4, 6, 6), (1, 7, 2), (3, 3, 4), (5, 4, 5),
      (7, 0, 3)],
    ![(6, 7, 5), (4, 3, 3), (2, 4, 2), (0, 0, 4), (5, 1, 0), (7, 5, 6), (1, 2, 7),
      (3, 6, 1)],
    ![(1, 6, 3), (3, 2, 5), (5, 5, 4), (7, 1, 2), (2, 0, 6), (0, 4, 0), (6, 3, 1),
      (4, 7, 7)],
    ![(5, 0, 1), (7, 4, 7), (1, 3, 6), (3, 7, 0), (6, 6, 4), (4, 2, 2), (2, 5, 3),
      (0, 1, 5)]]

private def inv5 : I → I → Triple :=
  ![![(5, 5, 5), (7, 1, 3), (1, 6, 2), (3, 2, 4), (6, 3, 0), (4, 7, 6), (2, 0, 7),
      (0, 4, 1)],
    ![(1, 3, 7), (3, 7, 1), (5, 0, 0), (7, 4, 6), (2, 5, 2), (0, 1, 4), (6, 6, 5),
      (4, 2, 3)],
    ![(6, 2, 1), (4, 6, 7), (2, 1, 6), (0, 5, 0), (5, 4, 4), (7, 0, 2), (1, 7, 3),
      (3, 3, 5)],
    ![(2, 4, 3), (0, 0, 5), (6, 7, 4), (4, 3, 2), (1, 2, 6), (3, 6, 0), (5, 1, 1),
      (7, 5, 7)],
    ![(3, 0, 6), (1, 4, 0), (7, 3, 1), (5, 7, 7), (0, 6, 3), (2, 2, 5), (4, 5, 4),
      (6, 1, 2)],
    ![(7, 6, 4), (5, 2, 2), (3, 5, 3), (1, 1, 5), (4, 0, 1), (6, 4, 7), (0, 3, 6),
      (2, 7, 0)],
    ![(0, 7, 2), (2, 3, 4), (4, 4, 5), (6, 0, 3), (3, 1, 7), (1, 5, 1), (7, 2, 0),
      (5, 6, 6)],
    ![(4, 1, 0), (6, 5, 6), (0, 2, 7), (2, 6, 1), (7, 7, 5), (5, 3, 3), (3, 4, 2),
      (1, 0, 4)]]

private def inv6 : I → I → Triple :=
  ![![(6, 6, 6), (4, 2, 0), (2, 5, 1), (0, 1, 7), (5, 0, 3), (7, 4, 5), (1, 3, 4),
      (3, 7, 2)],
    ![(2, 0, 4), (0, 4, 2), (6, 3, 3), (4, 7, 5), (1, 6, 1), (3, 2, 7), (5, 5, 6),
      (7, 1, 0)],
    ![(5, 1, 2), (7, 5, 4), (1, 2, 5), (3, 6, 3), (6, 7, 7), (4, 3, 1), (2, 4, 0),
      (0, 0, 6)],
    ![(1, 7, 0), (3, 3, 6), (5, 4, 7), (7, 0, 1), (2, 1, 5), (0, 5, 3), (6, 2, 2),
      (4, 6, 4)],
    ![(0, 3, 5), (2, 7, 3), (4, 0, 2), (6, 4, 4), (3, 5, 0), (1, 1, 6), (7, 6, 7),
      (5, 2, 1)],
    ![(4, 5, 7), (6, 1, 1), (0, 6, 0), (2, 2, 6), (7, 3, 2), (5, 7, 4), (3, 0, 5),
      (1, 4, 3)],
    ![(3, 4, 1), (1, 0, 7), (7, 7, 6), (5, 3, 0), (0, 2, 4), (2, 6, 2), (4, 1, 3),
      (6, 5, 5)],
    ![(7, 2, 3), (5, 6, 5), (3, 1, 4), (1, 5, 2), (4, 4, 6), (6, 0, 0), (0, 7, 1),
      (2, 3, 7)]]

private def inv7 : I → I → Triple :=
  ![![(7, 7, 7), (5, 3, 1), (3, 4, 0), (1, 0, 6), (4, 1, 2), (6, 5, 4), (0, 2, 5),
      (2, 6, 3)],
    ![(3, 1, 5), (1, 5, 3), (7, 2, 2), (5, 6, 4), (0, 7, 0), (2, 3, 6), (4, 4, 7),
      (6, 0, 1)],
    ![(4, 0, 3), (6, 4, 5), (0, 3, 4), (2, 7, 2), (7, 6, 6), (5, 2, 0), (3, 5, 1),
      (1, 1, 7)],
    ![(0, 6, 1), (2, 2, 7), (4, 5, 6), (6, 1, 0), (3, 0, 4), (1, 4, 2), (7, 3, 3),
      (5, 7, 5)],
    ![(1, 2, 4), (3, 6, 2), (5, 1, 3), (7, 5, 5), (2, 4, 1), (0, 0, 7), (6, 7, 6),
      (4, 3, 0)],
    ![(5, 4, 6), (7, 0, 0), (1, 7, 1), (3, 3, 7), (6, 2, 3), (4, 6, 5), (2, 1, 4),
      (0, 5, 2)],
    ![(2, 5, 0), (0, 1, 6), (6, 6, 7), (4, 2, 1), (1, 3, 5), (3, 7, 3), (5, 0, 2),
      (7, 4, 4)],
    ![(6, 3, 2), (4, 7, 4), (2, 0, 5), (0, 4, 3), (5, 5, 7), (7, 1, 1), (1, 6, 0),
      (3, 2, 6)]]

private def inverse (v : Triple) : Triple :=
  ![inv0, inv1, inv2, inv3, inv4, inv5, inv6, inv7] v.1 v.2.1 v.2.2

private lemma enough :
    (∀ t : Triple, images (inverse t) = t ∧ inverse (images t) = t) ∧
      (∀ t : Triple, ∀ x y : I, apply t (add x y) = add (apply t x) (apply t y)) :=
  by decide +kernel

private lemma span (f : I → I) (hf : ∀ x y, f (add x y) = add (f x) (f y)) (f0 : f 0 = 0)
    (v : Triple) (h : images v = (f 1, f 2, f 4)) : f = apply v := by
  have vals := congrArg Prod.fst h; change apply v 1 = f 1 at vals
  have val2 := congrArg (fun v : Triple => v.2.1) h
  have val4 := congrArg (fun v : Triple => v.2.2) h
  change apply v 2 = f 2 at val2; change apply v 4 = f 4 at val4
  have zero : apply v 0 = 0 := (by decide +kernel : ∀ v : Triple, apply v 0 = 0) v
  funext x; fin_cases x
  · exact f0.trans zero.symm
  · exact vals.symm
  · exact val2.symm
  · change f (add 1 2) = apply v (add 1 2); rw [hf, enough.2, vals, val2]
  · exact val4.symm
  · change f (add 1 4) = apply v (add 1 4); rw [hf, enough.2, vals, val4]
  · change f (add 2 4) = apply v (add 2 4); rw [hf, enough.2, val2, val4]
  · change f (add 1 (add 2 4)) = apply v (add 1 (add 2 4))
    rw [hf, hf, enough.2, enough.2, vals, val2, val4]

private def normal (s t : I) (g : I) : E :=
  τ (lin 0 s t g)

private def cob (u : E) (g : I) : E :=
  τ (mult g (residue u))

private def coc (f : I → E) : Prop :=
  ∀ x y : I, f (add x y) = f x + action x (f y)

private def localC (f : I → E) : Prop :=
  ∀ g : I, ∃ u : E, f g = cob u g

private def same (f h : I → E) : Prop :=
  ∃ u : E, ∀ g : I, f g = h g + cob u g

private lemma tauAct (x y : I) : action x (τ y) = τ y := by
  unfold action
  rw [(localFacts.2.2.1 y).2,
    show mult x 0 = 0 from (by decide +kernel : ∀ x : I, mult x 0 = 0) x,
    localFacts.2.2.2.2.1, add_zero]

private lemma can (s t : I) : coc (normal s t) ∧ localC (normal s t) := by
  constructor
  · intro x y; unfold normal; rw [tauAct]; change τ (apply (0, s, t) (add x y)) = _
    rw [enough.2, localFacts.2.1]; rfl
  · intro g
    obtain ⟨w, hw⟩ :=
      (by decide +kernel : ∀ s t g : I, ∃ w : I, lin 0 s t g = mult g w) s t g
    exact ⟨lift w, by unfold normal cob; rw [(localFacts.2.2.1 w).1, hw]⟩

private lemma evalInj {a b : Triple} (h : ∀ g : I, apply a g = apply b g) : a = b := by
  have e : images a = images b := Prod.ext (h 1) (Prod.ext (h 2) (h 4))
  exact (enough.1 a).2.symm.trans ((congrArg inverse e).trans (enough.1 b).2)

private lemma separate (a b c g : I) : lin a b c g = add (lin 0 b c g) (mult g a) := by
  exact
    (by decide +kernel : ∀ a b c g : I, lin a b c g = add (lin 0 b c g) (mult g a)) a b c
      g

private lemma classify (f : I → E) (hc : coc f) (hl : localC f) :
    ∃! p : I × I, same f (normal p.1 p.2) := by
  choose u hu using hl; let z := fun g => mult g (residue (u g))
  have vis (g : I) : f g = τ (z g) := hu g; have ti := localFacts.2.2.2.2.2.1
  have ad (g h : I) : z (add g h) = add (z g) (z h) := by
    apply ti
    rw [← vis, localFacts.2.1, hc, vis g, vis h, tauAct]
  have zero : z 0 = 0 := by
    have e := ad 0 0
    simpa only [(code.2.2 (z 0)).1, show add 0 0 = 0 from rfl] using e
  let v := inverse (z 1, z 2, z 4)
  have he : z = apply v := span z ad zero v (enough.1 _).1
  refine ⟨(v.2.1, v.2.2), ?_, ?_⟩
  · refine ⟨lift v.1, ?_⟩; intro g; rw [vis, he]
    change τ (lin v.1 v.2.1 v.2.2 g) = τ _ + τ _
    rw [separate, localFacts.2.1, (localFacts.2.2.1 _).1]
  · rintro ⟨b, c⟩ ⟨w, hw⟩
    have e : v = (residue w, b, c) := by
      apply evalInj; intro g; apply ti
      rw [← he, ← vis, hw]
      change τ (lin 0 b c g) + τ (mult g (residue w)) = τ (lin (residue w) b c g)
      rw [separate (residue w), localFacts.2.1]
    exact (congrArg Prod.snd e).symm

private def good (a : Triple) : Prop :=
  Function.Injective (apply a)

private instance instGood (a : Triple) : Decidable (good a) := by
  unfold good
  infer_instance

private def autos : Finset Triple :=
  univ.filter good

private def invApply (v : Triple) (g : I) : I :=
  ((List.finRange 8).find? (fun h => decide (apply v h = g))).getD 0

private lemma permInv :
    ∀ v : Triple,
      v ∈ autos → ∀ g : I, invApply v (apply v g) = g ∧ apply v (invApply v g) = g :=
  by decide +kernel

private noncomputable def glue (v : autos) : K ≃+ K
    where
  toFun x := elt (invApply v (elt.symm x))
  invFun x := elt (apply v (elt.symm x))
  left_inv
    x := by
    dsimp only
    rw [Equiv.symm_apply_apply, (permInv _ v.property _).2, Equiv.apply_symm_apply]
  right_inv
    x := by
    dsimp only
    rw [Equiv.symm_apply_apply, (permInv _ v.property _).1, Equiv.apply_symm_apply]
  map_add' x
    y := by
    obtain ⟨a, rfl⟩ := elt.surjective x; obtain ⟨b, rfl⟩ := elt.surjective y
    rw [← addK, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ←
      addK]
    apply congrArg elt; apply (mem_filter.mp v.property).2
    rw [(permInv _ v.property _).2, enough.2, (permInv _ v.property _).2,
      (permInv _ v.property _).2]

private lemma glueInv (v : autos) (g : I) : (glue v).symm (elt g) = elt (apply v g) := by
  change elt (apply v (elt.symm (elt g))) = _; rw [Equiv.symm_apply_apply]

private lemma gluings : Function.Bijective glue := by
  constructor
  · intro v w h; apply Subtype.ext; apply evalInj; intro g; apply elt.injective
    rw [← glueInv, ← glueInv, h]
  · intro j; let f := fun g => elt.symm (j.symm (elt g))
    have hf (g h : I) : f (add g h) = add (f g) (f h) := by
      apply elt.injective; unfold f
      rw [addK, Equiv.apply_symm_apply, map_add, addK, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    have z : f 0 = 0 := by
      apply elt.injective; unfold f
      rw [Equiv.apply_symm_apply, zeroK, map_zero]
    let a := inverse (f 1, f 2, f 4)
    have eq : f = apply a := span f hf z a (enough.1 _).1
    have g : good a := by
      change Function.Injective (apply a); rw [← eq]
      exact elt.symm.injective.comp (j.symm.injective.comp elt.injective)
    let v : autos := ⟨a, mem_filter.mpr ⟨mem_univ _, g⟩⟩; refine ⟨v, ?_⟩
    apply AddEquiv.symm_bijective.injective; ext k; obtain ⟨k, rfl⟩ := elt.surjective k
    rw [glueInv]; change elt (apply a k) = j.symm (elt k); rw [← eq]
    exact elt.apply_symm_apply _

private noncomputable def param (s t : I) (g : K) : R :=
  equiv C4 (normal s t (elt.symm g))

private lemma pt (s t g : I) : param s t (elt g) = equiv C4 (normal s t g) := by
  unfold param; rw [Equiv.symm_apply_apply]

private lemma written (s t : I) (g : K) :
    param s t g = emb (elt s * g ^ 2 + elt t * g ^ 4) := by
  obtain ⟨g, rfl⟩ := elt.surjective g; rw [pt]; change equiv C4 (τ (lin 0 s t g)) = emb _
  rw [← atTau]; apply congrArg emb; unfold lin
  simp only [four, sq, addK, mulK, zeroK, zero_mul, zero_add]; ring

private def isLocal (f : K → R) : Prop :=
  (∀ g h, f (g + h) = f g + (1 + emb g) * f h) ∧ ∀ g, ∃ w : R, f g = emb g * w

private def equals (f h : K → R) : Prop :=
  ∃ w : R, ∀ g, f g = h g + emb g * w

private noncomputable def fwd (f : I → E) (g : K) : R :=
  equiv C4 (f (elt.symm g))

private noncomputable def pull (f : K → R) (g : I) : E :=
  (equiv C4).symm (f (elt g))

private lemma transported (f : I → E) : isLocal (fwd f) ↔ coc f ∧ localC f := by
  have v (g : I) : fwd f (elt g) = equiv C4 (f g) := by
    unfold fwd
    rw [Equiv.symm_apply_apply]
  have prod (g : I) (w : E) : emb (elt g) * equiv C4 w = equiv C4 (cob w g) := by
    rw [atTau]; change L _ * L _ = L _; rw [← mulV, localFacts.1]; rfl
  constructor
  · rintro ⟨a, b⟩; constructor
    · intro g h; apply (equiv C4).injective; rw [map_add, actualAct]
      simpa only [← addK, v] using a (elt g) (elt h)
    · intro g; obtain ⟨w, hw⟩ := b (elt g); obtain ⟨w, rfl⟩ := (equiv C4).surjective w
      rw [v, prod] at hw; exact ⟨w, (equiv C4).injective hw⟩
  · rintro ⟨a, b⟩; constructor
    · intro g h; obtain ⟨g, rfl⟩ := elt.surjective g; obtain ⟨h, rfl⟩ := elt.surjective h
      rw [← addK, v, v, v, ← actualAct, ← map_add, a]
    · intro g; obtain ⟨g, rfl⟩ := elt.surjective g; obtain ⟨w, hw⟩ := b g
      refine ⟨equiv C4 w, ?_⟩; rw [v, prod, hw]

private lemma pullFwd (f : K → R) : fwd (pull f) = f := by funext g; simp [pull, fwd]

private lemma cobEq (f h : I → E) : equals (fwd f) (fwd h) ↔ same f h := by
  constructor
  · rintro ⟨w, hw⟩; obtain ⟨w, rfl⟩ := (equiv C4).surjective w; refine ⟨w, ?_⟩; intro g
    apply (equiv C4).injective; have e := hw (elt g); unfold fwd at e
    rw [Equiv.symm_apply_apply, atTau] at e
    change equiv C4 (f g) = equiv C4 (h g) + L _ * L _ at e
    rw [← mulV, localFacts.1] at e; rw [map_add]; exact e
  · rintro ⟨w, hw⟩; refine ⟨equiv C4 w, ?_⟩; intro z; obtain ⟨g, rfl⟩ := elt.surjective z
    unfold fwd; rw [Equiv.symm_apply_apply, atTau, hw, map_add]; change _ = _ + L _ * L _
    rw [← mulV, localFacts.1]; rfl

private lemma embPlus (u v : K) : emb (u + v) = emb u + emb v := by
  obtain ⟨u, rfl⟩ := elt.surjective u; obtain ⟨v, rfl⟩ := elt.surjective v
  rw [← addK, atTau, atTau, atTau, localFacts.2.1, map_add]

private lemma embInj : Function.Injective emb :=
  (equiv C4).injective.comp (localFacts.2.2.2.2.2.1.comp elt.symm.injective)

private noncomputable def injH : K →+ R
    where
  toFun := emb
  map_zero' := by rw [← zeroK, atTau, localFacts.2.2.2.2.1, map_zero]
  map_add' := embPlus

private lemma emul (g : K) (w : R) : emb g * w = emb (g * red w) := by
  obtain ⟨x, rfl⟩ := elt.surjective g; obtain ⟨v, rfl⟩ := (equiv C4).surjective w
  rw [atRed, ← mulK, atTau, atTau]; change L _ * L _ = L _; rw [← mulV, localFacts.1]

private noncomputable def anti (i : K ≃+ K) : K →+ (R × R) :=
  injH.prod (-(injH.comp i.toAddMonoidHom))

private def disappears (i : K ≃+ K) (f : K → R) : Prop :=
  ∃ x y : R,
    ∀ g : K,
      QuotientAddGroup.mk' (anti i).range (f g, 0) =
        QuotientAddGroup.mk' (anti i).range (emb g * x, emb g * y)

private lemma graph (i : K ≃+ K) (s t : I) :
    disappears i (param s t) ↔
      ∃ x y : K, ∀ g : K, elt s * g ^ 2 + elt t * g ^ 4 = g * x + i.symm (g * y) := by
  constructor
  · rintro ⟨x, y, eq⟩; refine ⟨red x, red y, ?_⟩; intro g
    obtain ⟨w, hw⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (eq g)
    obtain ⟨a, b⟩ :=
      Prod.mk.inj
        (show (emb w, -emb (i w)) = (param s t g - emb g * x, 0 - emb g * y) from hw)
    rw [zero_sub, neg_inj, emul] at b
    have v : w = i.symm (g * red y) := i.eq_symm_apply.mpr (embInj b)
    rw [written, emul] at a; apply embInj; rw [embPlus (g * red x), ← v]
    linear_combination -a
  · rintro ⟨x, y, h⟩; obtain ⟨u, rfl⟩ := redSurj x; obtain ⟨v, rfl⟩ := redSurj y
    refine ⟨u, v, ?_⟩; intro g; apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨i.symm (g * red v), Prod.ext ?_ ?_⟩
    · change emb (i.symm (g * red v)) = param s t g - emb g * u
      rw [written, h g, embPlus, emul]; abel
    · change -emb (i (i.symm (g * red v))) = 0 - emb g * v
      rw [i.apply_symm_apply, emul, zero_sub]

private lemma evalLin (v : Triple) (g : I) :
    elt (apply v g) =
      elt v.1 * elt g + elt v.2.1 * (elt g) ^ 2 + elt v.2.2 * (elt g) ^ 4 :=
  by simp only [apply, lin, addK, mulK, four, sq]; ring

private def belongs (v : Triple) (s t : I) : Prop :=
  ∃ y : I, s = mult v.2.1 (sq y) ∧ t = mult v.2.2 (four y)

private instance instBelongs (v : Triple) (s t : I) : Decidable (belongs v s t) := by
  unfold belongs; infer_instance

private lemma visible (v : autos) (s t : I) :
    disappears (glue v) (param s t) ↔ belongs v.val s t := by
  rw [graph]; constructor
  · rintro ⟨x, y, h⟩; obtain ⟨x, rfl⟩ := elt.surjective x
    obtain ⟨y, rfl⟩ := elt.surjective y; let a := add x (mult v.val.1 y)
    let b := mult v.val.2.1 (sq y); let c := mult v.val.2.2 (four y)
    have e : (0, s, t) = (a, b, c) := by
      apply evalInj; intro g; apply elt.injective
      rw [evalLin, evalLin]; have z := h (elt g)
      rw [← mulK g y, glueInv, evalLin, mulK] at z
      change
        elt 0 * elt g + elt s * (elt g) ^ 2 + elt t * (elt g) ^ 4 =
          elt a * elt g + elt b * (elt g) ^ 2 + elt c * (elt g) ^ 4
      unfold a b c; rw [zeroK, zero_mul, zero_add, addK]; simp only [mulK, sq, four]
      linear_combination z
    exact ⟨y, congrArg (fun w : Triple => w.2.1) e, congrArg (fun w : Triple => w.2.2) e⟩
  · rintro ⟨y, rfl, rfl⟩; refine ⟨-(elt v.val.1 * elt y), elt y, ?_⟩; intro g
    obtain ⟨g, rfl⟩ := elt.surjective g; rw [← mulK g y, glueInv, evalLin]
    simp only [mulK, sq, four]; ring

private abbrev N :=
  Fin 168

private def triple (i : N) : Triple :=
  (#[(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 0, 7),
          (0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (0, 5, 0), (0, 6, 0), (0, 7, 0),
          (1, 0, 0), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 2, 1), (1, 2, 6), (1, 2, 7),
          (1, 3, 3), (1, 3, 5), (1, 3, 6), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 5, 2),
          (1, 5, 5), (1, 5, 7), (1, 6, 1), (1, 6, 4), (1, 6, 5), (1, 7, 3), (1, 7, 4),
          (1, 7, 7), (2, 0, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 2, 3), (2, 2, 4),
          (2, 2, 7), (2, 3, 2), (2, 3, 4), (2, 3, 6), (2, 4, 2), (2, 4, 5), (2, 4, 7),
          (2, 5, 3), (2, 5, 5), (2, 5, 6), (2, 6, 1), (2, 6, 6), (2, 6, 7), (2, 7, 1),
          (2, 7, 2), (2, 7, 3), (3, 0, 0), (3, 1, 3), (3, 1, 4), (3, 1, 7), (3, 2, 2),
          (3, 2, 5), (3, 2, 7), (3, 3, 1), (3, 3, 6), (3, 3, 7), (3, 4, 2), (3, 4, 4),
          (3, 4, 6), (3, 5, 1), (3, 5, 4), (3, 5, 5), (3, 6, 1), (3, 6, 2), (3, 6, 3),
          (3, 7, 3), (3, 7, 5), (3, 7, 6), (4, 0, 0), (4, 1, 1), (4, 1, 6), (4, 1, 7),
          (4, 2, 1), (4, 2, 2), (4, 2, 3), (4, 3, 1), (4, 3, 4), (4, 3, 5), (4, 4, 3),
          (4, 4, 5), (4, 4, 6), (4, 5, 2), (4, 5, 4), (4, 5, 6), (4, 6, 3), (4, 6, 4),
          (4, 6, 7), (4, 7, 2), (4, 7, 5), (4, 7, 7), (5, 0, 0), (5, 1, 3), (5, 1, 5),
          (5, 1, 6), (5, 2, 1), (5, 2, 4), (5, 2, 5), (5, 3, 2), (5, 3, 5), (5, 3, 7),
          (5, 4, 3), (5, 4, 4), (5, 4, 7), (5, 5, 1), (5, 5, 2), (5, 5, 3), (5, 6, 2),
          (5, 6, 4), (5, 6, 6), (5, 7, 1), (5, 7, 6), (5, 7, 7), (6, 0, 0), (6, 1, 1),
          (6, 1, 2), (6, 1, 3), (6, 2, 3), (6, 2, 5), (6, 2, 6), (6, 3, 3), (6, 3, 4),
          (6, 3, 7), (6, 4, 1), (6, 4, 4), (6, 4, 5), (6, 5, 1), (6, 5, 6), (6, 5, 7),
          (6, 6, 2), (6, 6, 5), (6, 6, 7), (6, 7, 2), (6, 7, 4), (6, 7, 6), (7, 0, 0),
          (7, 1, 2), (7, 1, 5), (7, 1, 7), (7, 2, 2), (7, 2, 4), (7, 2, 6), (7, 3, 1),
          (7, 3, 2), (7, 3, 3), (7, 4, 1), (7, 4, 6), (7, 4, 7), (7, 5, 3), (7, 5, 4),
          (7, 5, 7), (7, 6, 3), (7, 6, 5), (7, 6, 6), (7, 7, 1), (7, 7, 4), (7, 7, 5)] :
        Array Triple).getD
    i.val (0, 0, 0)

private def rev (p : Triple) : N :=
  Fin.ofNat 168
    ((#[0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0,
            0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0,
            0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 16,
            0, 17, 0, 0, 18, 0, 0, 0, 0, 19, 20, 0, 0, 0, 21, 0, 22, 23, 0, 0, 24, 25, 26,
            0, 0, 0, 0, 0, 0, 27, 0, 0, 28, 0, 29, 0, 30, 0, 0, 31, 32, 0, 0, 0, 0, 0, 33,
            34, 0, 0, 35, 36, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 38, 39, 0, 0, 0, 0, 0, 40,
            41, 0, 0, 42, 0, 0, 43, 0, 44, 0, 45, 0, 0, 0, 46, 0, 0, 47, 0, 48, 0, 0, 0,
            49, 0, 50, 51, 0, 0, 52, 0, 0, 0, 0, 53, 54, 0, 55, 56, 57, 0, 0, 0, 0, 58, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 60, 0, 0, 61, 0, 0, 62, 0, 0, 63, 0, 64, 0, 65,
            0, 0, 0, 0, 66, 67, 0, 0, 68, 0, 69, 0, 70, 0, 0, 71, 0, 0, 72, 73, 0, 0, 0,
            74, 75, 76, 0, 0, 0, 0, 0, 0, 0, 77, 0, 78, 79, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0,
            81, 0, 0, 0, 0, 82, 83, 0, 84, 85, 86, 0, 0, 0, 0, 0, 87, 0, 0, 88, 89, 0, 0,
            0, 0, 0, 90, 0, 91, 92, 0, 0, 0, 93, 0, 94, 0, 95, 0, 0, 0, 0, 96, 97, 0, 0,
            98, 0, 0, 99, 0, 0, 100, 0, 101, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0,
            104, 105, 0, 0, 106, 0, 0, 107, 108, 0, 0, 0, 0, 109, 0, 0, 110, 0, 111, 0, 0,
            0, 112, 113, 0, 0, 114, 0, 115, 116, 117, 0, 0, 0, 0, 0, 0, 118, 0, 119, 0,
            120, 0, 0, 121, 0, 0, 0, 0, 122, 123, 124, 0, 0, 0, 0, 0, 0, 0, 0, 125, 126,
            127, 0, 0, 0, 0, 0, 0, 0, 128, 0, 129, 130, 0, 0, 0, 0, 131, 132, 0, 0, 133,
            0, 134, 0, 0, 135, 136, 0, 0, 0, 137, 0, 0, 0, 0, 138, 139, 0, 0, 140, 0, 0,
            141, 0, 142, 0, 0, 143, 0, 144, 0, 145, 0, 146, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            147, 0, 0, 148, 0, 149, 0, 0, 150, 0, 151, 0, 152, 0, 0, 153, 154, 155, 0, 0,
            0, 0, 0, 156, 0, 0, 0, 0, 157, 158, 0, 0, 0, 159, 160, 0, 0, 161, 0, 0, 0,
            162, 0, 163, 164, 0, 0, 165, 0, 0, 166, 167, 0, 0] :
          Array ℕ).getD
      (64 * p.1.val + 8 * p.2.1.val + p.2.2.val) 0)

private lemma enum :
    (∀ i : N, triple i ∈ autos ∧ rev (triple i) = i) ∧
      ∀ p : Triple, p ∈ autos → triple (rev p) = p :=
  by decide +kernel

set_option maxRecDepth 8192 in
private def elAutos : N ≃ autos
    where
  toFun i := ⟨triple i, (enum.1 i).1⟩
  invFun v := rev v.val
  left_inv i := by change rev (triple i) = i; exact (enum.1 i).2
  right_inv
    v := by
    apply Subtype.ext; change triple (rev v.val) = v.val
    exact enum.2 _ v.property

private noncomputable def maps : N ≃ (K ≃+ K) :=
  elAutos.trans (Equiv.ofBijective glue gluings)

private def kind (i : N) : Fin 10 :=
  Fin.ofNat 10
    ((#[1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 4, 6, 8, 9, 6, 5, 8, 3, 9, 5, 8, 7,
            5, 4, 3, 7, 4, 9, 3, 7, 6, 0, 3, 6, 7, 4, 3, 5, 6, 5, 9, 8, 6, 4, 9, 4, 7, 7,
            5, 8, 8, 9, 3, 0, 5, 6, 9, 7, 8, 5, 4, 9, 7, 8, 9, 3, 6, 8, 4, 7, 3, 6, 3, 5,
            4, 0, 3, 8, 9, 9, 7, 4, 4, 5, 3, 7, 6, 3, 5, 8, 7, 6, 4, 8, 9, 5, 6, 0, 5, 7,
            8, 9, 3, 8, 6, 3, 7, 7, 9, 4, 6, 5, 9, 3, 4, 5, 8, 4, 6, 0, 3, 4, 5, 4, 8, 6,
            8, 5, 7, 5, 9, 6, 6, 7, 3, 3, 9, 8, 9, 7, 4, 0, 4, 7, 9, 7, 3, 6, 4, 6, 8, 5,
            3, 4, 9, 8, 3, 6, 9, 5, 8, 7, 5] :
          Array ℕ).getD
      i.val 0)

private def shape (k : Fin 10) (s t : I) : Prop :=
  if k.val = 0 then s = 0 ∧ t = 0
  else
    if k.val = 1 then s = 0
    else if k.val = 2 then t = 0 else t = mult (Fin.ofNat 8 (k.val - 2)) (sq s)

private instance instShape (k : Fin 10) (s t : I) : Decidable (shape k s t) := by
  unfold shape; infer_instance

private lemma split : ∀ i : N, ∀ s t : I, belongs (triple i) s t ↔ shape (kind i) s t :=
  by decide +kernel

private lemma howMany :
    ∀ k : Fin 10,
      (univ.filter (fun i : N => kind i = k)).card = (if k.val < 3 then 7 else 21) :=
  by decide +kernel

private lemma partition :
    (∀ k : Fin 9, (univ.filter (fun st : I × I => shape k.succ st.1 st.2)).card = 8) ∧
      (∀ s t : I,
        s ≠ 0 ∨ t ≠ 0 → (univ.filter (fun k : Fin 9 => shape k.succ s t)).card = 1) :=
  by decide +kernel

private noncomputable def coeff (j : Fin 7) : K :=
  elt (Fin.ofNat 8 (j.val + 1))

private lemma uniqueCoeff (x : K) (hx : x ≠ 0) : ∃! j : Fin 7, coeff j = x := by
  obtain ⟨q, rfl⟩ := elt.surjective x
  have z : q ≠ 0 := by intro h; subst q; exact hx zeroK
  have v : 0 < q.val := Fin.pos_iff_ne_zero.mpr z
  let j : Fin 7 := ⟨q.val - 1, by have h := q.isLt; omega⟩; refine ⟨j, ?_, ?_⟩
  · unfold coeff; apply congrArg elt; apply Fin.ext; change (q.val - 1 + 1) % 8 = q.val
    have h := q.isLt; omega
  · intro k h; apply Fin.ext; have e := congrArg Fin.val (elt.injective h)
    change (k.val + 1) % 8 = q.val at e; change k.val = q.val - 1; have l := k.isLt; omega

private def locus (k : Fin 10) (s t : K) : Prop :=
  if k.val = 0 then s = 0 ∧ t = 0
  else
    if k.val = 1 then s = 0
    else if k.val = 2 then t = 0 else t = coeff (Fin.ofNat 7 (k.val - 3)) * s ^ 2

private lemma loc (k : Fin 10) (s t : I) : locus k (elt s) (elt t) ↔ shape k s t := by
  have e :
    (Fin.ofNat 8 ((Fin.ofNat 7 (k.val - 3)).val + 1)) = Fin.ofNat 8 (k.val - 2) ∨
      k.val < 3 :=
    (by decide +kernel :
        ∀ k : Fin 10,
          (Fin.ofNat 8 ((Fin.ofNat 7 (k.val - 3)).val + 1)) = Fin.ofNat 8 (k.val - 2) ∨
            k.val < 3)
      k
  have zz (x : I) : elt x = 0 ↔ x = 0 := by
    calc
      (elt x = 0) ↔ elt x = elt 0 := by rw [zeroK]
      _ ↔ _ := elt.injective.eq_iff
  unfold locus shape; split_ifs
  · simp only [zz]
  · exact zz s
  · exact zz t
  · rename_i a b c; have v := k.isLt
    rw [coeff, e.resolve_right (by omega), pow_two, ← mulK, ← mulK, elt.injective.eq_iff]
    rfl

private lemma classifyK (f : K → R) (h : isLocal f) :
    ∃! p : K × K, equals f (fun g => emb (p.1 * g ^ 2 + p.2 * g ^ 4)) := by
  have l := (transported (pull f)).mp ((pullFwd f).symm ▸ h)
  obtain ⟨⟨s, t⟩, rep, unique⟩ := classify _ l.1 l.2
  have bridge (s t : I) :
    equals f (fun g => emb (elt s * g ^ 2 + elt t * g ^ 4)) ↔
      same (pull f) (normal s t) := by
    have e : (fun g => emb (elt s * g ^ 2 + elt t * g ^ 4)) = fwd (normal s t) :=
      funext fun g => (written s t g).symm
    rw [e, ← cobEq, pullFwd]
  refine ⟨(elt s, elt t), (bridge ..).2 rep, ?_⟩; rintro ⟨u, v⟩ hh
  obtain ⟨u, rfl⟩ := elt.surjective u; obtain ⟨v, rfl⟩ := elt.surjective v
  have uu := unique (u, v) ((bridge u v).1 hh)
  exact Prod.ext (congrArg elt (Prod.mk.inj uu).1) (congrArg elt (Prod.mk.inj uu).2)

private lemma normalized (s t : K) : isLocal (fun g => emb (s * g ^ 2 + t * g ^ 4)) := by
  obtain ⟨s, rfl⟩ := elt.surjective s; obtain ⟨t, rfl⟩ := elt.surjective t
  have f : (fun g => emb (elt s * g ^ 2 + elt t * g ^ 4)) = fwd (normal s t) :=
    funext fun g => (written s t g).symm
  rw [f, transported]; exact can s t

set_option maxRecDepth 8192 in
private lemma kernelForm (i : N) (s t : K) :
    disappears (maps i) (fun g => emb (s * g ^ 2 + t * g ^ 4)) ↔ locus (kind i) s t := by
  obtain ⟨s, rfl⟩ := elt.surjective s; obtain ⟨t, rfl⟩ := elt.surjective t
  have f : (fun g => emb (elt s * g ^ 2 + elt t * g ^ 4)) = param s t :=
    funext fun g => (written s t g).symm
  rw [f]
  exact ((visible (elAutos i) s t).trans (split i s t)).trans (loc (kind i) s t).symm

private lemma eight (k : Fin 9) : Nat.card { p : K × K // locus k.succ p.1 p.2 } = 8 := by
  let P := fun st : I × I => shape k.succ st.1 st.2
  let Q := fun st : K × K => locus k.succ st.1 st.2
  let e : ({ v // P v } ≃ { v // Q v }) :=
    Equiv.subtypeEquiv (elt.prodCongr elt) (fun v => (loc k.succ v.1 v.2).symm)
  rw [← Nat.card_congr e]; change Nat.card { v : I × I // shape k.succ v.1 v.2 } = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact partition.1 k

private lemma part (s t : K) (h : s ≠ 0 ∨ t ≠ 0) :
    Nat.card { j : Fin 9 // locus j.succ s t } = 1 := by
  obtain ⟨s, rfl⟩ := elt.surjective s; obtain ⟨t, rfl⟩ := elt.surjective t
  have z : s ≠ 0 ∨ t ≠ 0 := h.imp (fun e u => e (u ▸ zeroK)) (fun e u => e (u ▸ zeroK))
  let e :
    ({ j : Fin 9 // locus j.succ (elt s) (elt t) } ≃ { j : Fin 9 // shape j.succ s t }) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun j => loc j.succ s t)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact partition.2 s t z

private lemma oneVec {A : Type*} [CommRing A] : L (![1, 0, 0] : J → A) = 1 := by
  simp [valL, Fin.sum_univ_succ]

private lemma rootVec {A : Type*} [CommRing A] :
    L (![0, 1, 0] : J → A) = AdjoinRoot.root (modulus A) := by
  simp [valL, Fin.sum_univ_succ]

private lemma redBasis :
    (red 1 = 1) ∧ red (AdjoinRoot.root (modulus C4)) = AdjoinRoot.root (modulus B) := by
  have a (v : E) : red (L v) = elt (residue v) := atRed v
  constructor
  · rw [← oneVec (A := C4), a, show residue (![1, 0, 0] : E) = 1 by
    decide +kernel]
    change L (bits 1) = _
    rw [show bits 1 = (![1, 0, 0] : J → B) by decide +kernel, oneVec]
  · rw [← rootVec (A := C4), a, show residue (![0, 1, 0] : E) = 2 by
    decide +kernel]
    change L (bits 2) = _
    rw [show bits 2 = (![0, 1, 0] : J → B) by decide +kernel, rootVec]

private noncomputable def ρ : R →+* K
    where
  toFun := red
  map_zero' := by
    have h := (redRing 0 0).1; rw [zero_add] at h
    exact add_eq_left.mp h.symm
  map_one' := redBasis.1
  map_add' x y := (redRing x y).1
  map_mul' x y := (redRing x y).2

private instance inst2 : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private lemma irred : Irreducible (modulus B) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree]; decide
  · intro x; change ¬eval x (X ^ 3 + X + 1) = 0
    simpa using (by decide +kernel : ∀ x : B, x ^ 3 + x + 1 ≠ 0) x

private lemma laws (g h : K) : 1 + emb (g + h) = (1 + emb g) * (1 + emb h) := by
  have z : red (emb h) = 0 := by
    obtain ⟨v, rfl⟩ := elt.surjective h
    rw [atTau, atRed, (localFacts.2.2.1 v).2, zeroK]
  have kill : emb g * emb h = 0 := by rw [emul, z, mul_zero]; exact injH.map_zero
  rw [embPlus]; linear_combination -kill

/-- **Which locally trivial classes disappear under antidiagonal gluing?** Let $R=(\mathbf
Z/4\mathbf Z)[u]/(u^3+u+1)$, $k=R/2R=\mathbf F_8$, $E=(R,+)$ and $G=(k,+)$. For $z\in k$ put
$\tau(z)=2\widetilde z$ for any lift to $R$. Let $g\in G$ act on $E$ by multiplication by
$1+\tau(g)$. Let $L\subset H^1(G,E)$ be the classes trivial on every cyclic subgroup. For
each $\mathbf F_2$-linear automorphism $\iota$ of $k$ form
$$J_\iota=(E\oplus E)/\{(\tau(z),-\tau(\iota z)):z\in k\}.$$
Let $V_\iota$ be the kernel of $L\to H^1(G,J_\iota)$ induced by the first summand.

Every class of $L$ has a unique representative $g\mapsto\tau(sg^2+tg^4)$ with $s,t\in k$. Of
the 168 gluings, seven have zero kernel. Each of the two axes $s=0$, $t=0$ occurs as the
kernel for seven gluings. For each $\lambda\in k^\times$ the subgroup $t=\lambda s^2$ occurs
for 21 gluings. These nine distinct subgroups of order eight partition the 63 nonzero
classes after the zero class is removed. This is a finite group-cohomology model, without
any assertion of realization by an abelian variety.

Source: J. E. Cremona and B. Mazur, [Visualizing elements in the Shafarevich-Tate group](https://swc-math.github.io/aws/1999/99MazurCremonaV.pdf#page=9), §3, pp. 8–9, visibility and congruence moduli. The antidiagonal quotient is the source construction; the rank-three finite modules, cyclic restrictions and exact kernels are derived here.
-/
public theorem visibility_spread_for_antidiagonal_gluings_of_rank_three_modules :
    let p : Polynomial (ZMod 2) := X ^ 3 + X + 1
    let q : Polynomial (ZMod 4) := X ^ 3 + X + 1
    let k := AdjoinRoot p
    let R := AdjoinRoot q
    Irreducible p ∧
      Nat.card k = 8 ∧
        ∃ (ρ : R →+* k) (τ : k →+ R),
          Function.Surjective ρ ∧
            ρ (AdjoinRoot.root q) = AdjoinRoot.root p ∧
              Function.Injective τ ∧
                (∀ x : R, τ (ρ x) = 2 * x) ∧
                  (∀ g h : k, 1 + τ (g + h) = (1 + τ g) * (1 + τ h)) ∧
                    let coc (f : k → R) : Prop :=
                      (∀ g h, f (g + h) = f g + (1 + τ g) * f h) ∧
                        ∀ g, ∃ x : R, f g = τ g * x
                    let norm (s t g : k) := τ (s * g ^ 2 + t * g ^ 4)
                    let same (f h : k → R) : Prop := ∃ x : R, ∀ g, f g = h g + τ g * x
                    (∀ s t : k, coc (norm s t)) ∧
                      (∀ f : k → R, coc f → ∃! st : k × k, same f (norm st.1 st.2)) ∧
                        ∃ (ι : Fin 168 ≃ (k ≃+ k)) (kind : Fin 168 → Fin 10) (coeffs :
                          Fin 7 → k),
                          (∀ j, coeffs j ≠ 0) ∧
                            (∀ x : k, x ≠ 0 → ∃! j, coeffs j = x) ∧
                              let locus (a : Fin 10) (s t : k) : Prop :=
                                if a.val = 0 then s = 0 ∧ t = 0
                                else
                                  if a.val = 1 then s = 0
                                  else
                                    if a.val = 2 then t = 0
                                    else t = coeffs (Fin.ofNat 7 (a.val - 3)) * s ^ 2
                              (∀ i : Fin 168,
                                  ∀ s t : k,
                                    let graph : k →+ (R × R) :=
                                      τ.prod (-(τ.comp (ι i).toAddMonoidHom))
                                    let mk := QuotientAddGroup.mk' graph.range
                                    (∃ x y : R,
                                        ∀ g : k,
                                          mk (norm s t g, 0) = mk (τ g * x, τ g * y)) ↔
                                      locus (kind i) s t) ∧
                                (∀ a : Fin 10,
                                    (univ.filter (fun i => kind i = a)).card =
                                      if a.val < 3 then 7 else 21) ∧
                                  (∀ j : Fin 9,
                                      Nat.card { st : k × k // locus j.succ st.1 st.2 } =
                                        8) ∧
                                    (∀ s t : k,
                                      s ≠ 0 ∨ t ≠ 0 →
                                        Nat.card { j : Fin 9 // locus j.succ s t } = 1) := by
  intro p q k R0
  refine ⟨irred, ?_, ρ, injH, redSurj, redBasis.2, embInj, allLift, laws, ?_⟩
  · exact (Nat.card_congr elt.symm).trans (Nat.card_fin 8)
  · intro coc norm same
    refine ⟨normalized, classifyK, maps, kind, coeff, ?_, uniqueCoeff, ?_⟩
    · intro j h; have h' : elt (Fin.ofNat 8 (j.val + 1)) = elt 0 := h.trans zeroK.symm
      have e := congrArg Fin.val (elt.injective h'); change (j.val + 1) % 8 = 0 at e
      have l := j.isLt; omega
    · intro locus; refine ⟨?_, howMany, eight, part⟩; intro i s t graph mk
      exact kernelForm i s t


end AntidiagonalVisibility
