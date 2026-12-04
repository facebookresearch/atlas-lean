/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Free
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-!
# An algebra homomorphism that does not preserve smooth operations

The separating example uses an ultrafilter field of real functions. Its coordinate
and sine-coordinate are algebraically independent. Formal smoothness of characteristic-zero
field extensions supplies an algebraic first-order lift that fixes the coordinate but changes
its sine-coordinate. The smooth first-order structure, in contrast, takes zero tangent to
zero tangent. All fixture definitions and auxiliary results remain private to this test.
-/

noncomputable section

open CategoryTheory Filter Set Polynomial
open scoped ContDiff Manifold
open SyntheticDifferentialGeometry SyntheticDifferentialGeometry.CInfinityRing

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.NonSmoothTests

private def germRepresentative {α : Type} {l : Filter α} {R : CInfinityRing}
    (a : Germ l R) : α → R := Quotient.out a

private lemma germRepresentative_eq {α : Type} {l : Filter α} {R : CInfinityRing}
    (a : Germ l R) : Germ.ofFun (germRepresentative a) = a := Quotient.out_eq a

private lemma germRepresentative_ofFun {α : Type} {l : Filter α} {R : CInfinityRing}
    (f : α → R) : germRepresentative (Germ.ofFun f : Germ l R) =ᶠ[l] f :=
  Germ.coe_eq.mp (germRepresentative_eq (Germ.ofFun f))

private def germRing {α : Type} (l : Filter α) (R : CInfinityRing) : CInfinityRing where
  Carrier := Germ l R
  eval f a := Germ.ofFun (fun x ↦ R.eval f (fun i ↦ germRepresentative (a i) x))
  eval_proj i a := by
    calc
      Germ.ofFun (fun x ↦ R.eval (SmoothOperation.proj _ i)
          (fun j ↦ germRepresentative (a j) x)) = Germ.ofFun (germRepresentative (a i)) :=
        congrArg Germ.ofFun (funext (fun x ↦ R.eval_proj i _))
      _ = a i := germRepresentative_eq _
  eval_subst f g a := by
    apply Germ.coe_eq.mpr
    have hrep : ∀ᶠ x in l, ∀ i,
        germRepresentative (Germ.ofFun (fun x ↦ R.eval (g i)
          (fun j ↦ germRepresentative (a j) x))) x =
            R.eval (g i) (fun j ↦ germRepresentative (a j) x) :=
      Filter.eventually_all.mpr (fun i ↦ germRepresentative_ofFun _)
    filter_upwards [hrep] with x hx
    rw [R.eval_subst]
    congr 1
    funext i
    exact (hx i).symm

private lemma germRing_eval_ofFun {α : Type} (l : Filter α) (R : CInfinityRing)
    {n : ℕ} (f : SmoothOperation n) (a : Fin n → α → R) :
    (germRing l R).eval f (fun i ↦ Germ.ofFun (a i)) =
      Germ.ofFun (fun x ↦ R.eval f (fun i ↦ a i x)) := by
  apply Germ.coe_eq.mpr
  filter_upwards [Filter.eventually_all.mpr (fun i ↦ germRepresentative_ofFun (a i))] with x hx
  congr 1
  funext i
  exact hx i

private instance germAlgebra {α : Type} (l : Filter α) {R : Type}
    [CommRing R] [Algebra ℝ R] : Algebra ℝ (Germ l R) :=
  (show ℝ →+* Germ l R from {
    toFun := fun r ↦ Germ.const (algebraMap ℝ R r)
    map_one' := congrArg Germ.const ((algebraMap ℝ R).map_one)
    map_zero' := congrArg Germ.const ((algebraMap ℝ R).map_zero)
    map_add' r s := congrArg Germ.const ((algebraMap ℝ R).map_add r s)
    map_mul' r s := congrArg Germ.const ((algebraMap ℝ R).map_mul r s) }).toAlgebra

private def germRingAlgEquiv {α : Type} (l : Filter α) (R : CInfinityRing) :
    germRing l R ≃ₐ[ℝ] Germ l R where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' a b := by
    induction a, b using Germ.inductionOn₂ with | h a b =>
    change (germRing l R).eval (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1)
      ![Germ.ofFun a, Germ.ofFun b] = Germ.ofFun (fun x ↦ a x + b x)
    have hh := germRing_eval_ofFun l R
      (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1) ![a, b]
    have ht : (fun i : Fin 2 ↦ (Germ.ofFun (![a, b] i) : Germ l R)) =
        ![Germ.ofFun a, Germ.ofFun b] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i
    rw [ht] at hh
    exact hh.trans (congrArg Germ.ofFun (funext (fun x ↦ by
      have ht : (fun i ↦ ![a, b] i x) = ![a x, b x] := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i
      rw [ht]
      rfl)))
  map_mul' a b := by
    induction a, b using Germ.inductionOn₂ with | h a b =>
    change (germRing l R).eval (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1)
      ![Germ.ofFun a, Germ.ofFun b] = Germ.ofFun (fun x ↦ a x * b x)
    have hh := germRing_eval_ofFun l R
      (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1) ![a, b]
    have ht : (fun i : Fin 2 ↦ (Germ.ofFun (![a, b] i) : Germ l R)) =
        ![Germ.ofFun a, Germ.ofFun b] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i
    rw [ht] at hh
    exact hh.trans (congrArg Germ.ofFun (funext (fun x ↦ by
      have ht : (fun i ↦ ![a, b] i x) = ![a x, b x] := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i
      rw [ht]
      rfl)))
  commutes' r := by
    change Germ.ofFun (fun x ↦ R.eval (SmoothOperation.constant 0 r)
      (fun i ↦ germRepresentative (Fin.elim0 i) x)) = Germ.const (R.scalar r)
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x ↦ R.eval_constant r _)

private def germMap {α : Type} (l : Filter α) {R S : CInfinityRing} (h : Hom R S) :
    Hom (germRing l R) (germRing l S) where
  toFun := Germ.map h
  map_eval f a := by
    have ha : (fun i ↦ Germ.ofFun (germRepresentative (a i))) = a :=
      funext (fun i ↦ germRepresentative_eq (a i))
    change Germ.map h ((germRing l R).eval f a) =
      (germRing l S).eval f (fun i ↦ Germ.map h (a i))
    rw [← ha, germRing_eval_ofFun, Germ.map_coe]
    simp_rw [Germ.map_coe]
    rw [germRing_eval_ofFun]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x ↦ h.map_eval f (fun i ↦ germRepresentative (a i) x))

private def germCongrAlgEquiv {α : Type} (l : Filter α) {R S : Type}
    [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    [Algebra ℝ (Germ l R)] [Algebra ℝ (Germ l S)]
    (e : R ≃ₐ[ℝ] S)
    (hR : ∀ r, algebraMap ℝ (Germ l R) r = Germ.const (algebraMap ℝ R r))
    (hS : ∀ r, algebraMap ℝ (Germ l S) r = Germ.const (algebraMap ℝ S r)) :
    Germ l R ≃ₐ[ℝ] Germ l S where
  toFun := Germ.map e
  invFun := Germ.map e.symm
  left_inv a := by induction a using Germ.inductionOn with | h a =>
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall (fun x ↦ e.symm_apply_apply (a x)))
  right_inv a := by induction a using Germ.inductionOn with | h a =>
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall (fun x ↦ e.apply_symm_apply (a x)))
  map_add' a b := by induction a, b using Germ.inductionOn₂ with | h a b =>
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall (fun x ↦ e.map_add (a x) (b x)))
  map_mul' a b := by induction a, b using Germ.inductionOn₂ with | h a b =>
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall (fun x ↦ e.map_mul (a x) (b x)))
  commutes' r := by
    rw [hR, hS, Germ.map_const]
    exact congrArg Germ.const (e.commutes r)

private lemma operationDifferentiable {n : ℕ} (f : SmoothOperation n) :
    Differentiable ℝ f := f.contMDiff.contDiff.differentiable (by simp)

private def baseTuple {n : ℕ} (a : Fin n → DualNumber ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (a i).fst)

private def tangentTuple {n : ℕ} (a : Fin n → DualNumber ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (a i).snd)

private def realDual : CInfinityRing where
  Carrier := DualNumber ℝ
  eval f a := (f (baseTuple a), fderiv ℝ f (baseTuple a) (tangentTuple a))
  eval_proj i a := by
    apply TrivSqZeroExt.ext
    · rfl
    · change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin _) ↦ x i)
        (baseTuple a) (tangentTuple a) = (a i).snd
      rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (baseTuple a) i).fderiv]
      rfl
  eval_subst f g a := by
    apply TrivSqZeroExt.ext
    · rfl
    · let x := baseTuple a
      let v := tangentTuple a
      have hg : DifferentiableAt ℝ (SmoothOperation.tuple g) x :=
        (SmoothOperation.tuple g).contMDiff.contDiff.differentiable (by simp) x
      have ht : fderiv ℝ (SmoothOperation.tuple g) x v =
          WithLp.toLp 2 (fun i ↦ fderiv ℝ (g i) x v) := by
        apply (WithLp.equiv 2 (Fin _ → ℝ)).injective
        funext i
        have hi : HasFDerivAt (g i)
            (PiLp.proj 2 (fun _ ↦ ℝ) i ∘L fderiv ℝ (SmoothOperation.tuple g) x) x :=
          (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (SmoothOperation.tuple g x) i).comp x hg.hasFDerivAt
        exact (congrArg (fun L ↦ L v) hi.fderiv).symm
      change fderiv ℝ (⇑f ∘ ⇑(SmoothOperation.tuple g)) x v =
        fderiv ℝ f (SmoothOperation.tuple g x) (WithLp.toLp 2 (fun i ↦ fderiv ℝ (g i) x v))
      rw [fderiv_comp x (operationDifferentiable f _) hg]
      exact congrArg (fun v ↦ fderiv ℝ f (SmoothOperation.tuple g x) v) ht

private lemma realDual_scalar (r : ℝ) : realDual.scalar r = TrivSqZeroExt.inl r := by
  apply TrivSqZeroExt.ext
  · rfl
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ r) _ _ = 0
    simp

private lemma addJet (a b : DualNumber ℝ) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1)
      (baseTuple ![a, b]) (tangentTuple ![a, b]) = a.snd + b.snd := by
  have hh := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (baseTuple ![a, b]) (0 : Fin 2)).add
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (baseTuple ![a, b]) (1 : Fin 2))
  exact (congrArg (fun L ↦ L (tangentTuple ![a, b])) hh.fderiv).trans rfl

private lemma mulJet (a b : DualNumber ℝ) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1)
      (baseTuple ![a, b]) (tangentTuple ![a, b]) = a.fst * b.snd + a.snd * b.fst := by
  have hh := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (baseTuple ![a, b]) (0 : Fin 2)).mul
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (baseTuple ![a, b]) (1 : Fin 2))
  calc
    _ = (baseTuple ![a, b] 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 +
        baseTuple ![a, b] 1 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)
          (tangentTuple ![a, b]) :=
      congrArg (fun L ↦ L (tangentTuple ![a, b])) hh.fderiv
    _ = a.fst * b.snd + b.fst * a.snd := rfl
    _ = _ := by rw [mul_comm b.fst a.snd]

private def realDualAlgEquiv : realDual ≃ₐ[ℝ] DualNumber ℝ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' a b := TrivSqZeroExt.ext rfl (addJet a b)
  map_mul' a b := TrivSqZeroExt.ext rfl (mulJet a b)
  commutes' r := realDual_scalar r

private lemma periodicPolynomial_zero (p : Polynomial (Polynomial ℝ))
    (hp : ∀ x : ℝ, (p.map (Polynomial.evalRingHom (Real.sin x))).eval x = 0) : p = 0 := by
  have hmap (z : ℝ) : p.map (Polynomial.evalRingHom (Real.sin z)) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Function.Injective (fun n : ℕ ↦ z + n * (2 * Real.pi)) := by
      intro n m hnm
      exact_mod_cast (mul_right_cancel₀ (ne_of_gt Real.two_pi_pos) (add_left_cancel hnm))
    apply (Set.infinite_range_of_injective hinj).mono
    rintro x ⟨n, rfl⟩
    change (p.map (Polynomial.evalRingHom (Real.sin z))).eval (z + n * (2 * Real.pi)) = 0
    simpa only [Real.sin_add_nat_mul_two_pi] using hp (z + n * (2 * Real.pi))
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change p.coeff i = 0
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono
  intro y hy
  obtain ⟨z, _, hz⟩ := Real.bijOn_sin.surjOn hy
  have hh := congrArg (fun q : Polynomial ℝ ↦ q.coeff i) (hmap z)
  change (p.coeff i).eval y = 0
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, hz,
    Polynomial.coe_evalRingHom] using hh

private def twoPolynomialEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private lemma twoPolynomial_eval (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((twoPolynomialEquiv p).map (Polynomial.evalRingHom y)).eval x =
      MvPolynomial.eval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [twoPolynomialEquiv, MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add]
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul]
    rw [hp]
    congr 1
    fin_cases i
    · simp [twoPolynomialEquiv, MvPolynomial.finSuccEquiv_apply]
    · change ((twoPolynomialEquiv (MvPolynomial.X (Fin.succ (0 : Fin 1)))).map
        (Polynomial.evalRingHom y)).eval x =
          MvPolynomial.eval ![x, y] (MvPolynomial.X (Fin.succ (0 : Fin 1)))
      dsimp only [twoPolynomialEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
      rw [MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))]
      simp

private lemma polynomialGraph_nonzero (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) :
    ∃ x : ℝ, MvPolynomial.eval ![x, Real.sin x] p ≠ 0 := by
  by_contra! h
  have hh := periodicPolynomial_zero (twoPolynomialEquiv p) (fun x ↦ by
    rw [twoPolynomial_eval]
    exact h x)
  exact hp (twoPolynomialEquiv.injective (hh.trans (map_zero _).symm))

private def graphNonzeroSets : Set (Set ℝ) :=
  {s | ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧
    s = {x | MvPolynomial.eval ![x, Real.sin x] p ≠ 0}}

private lemma graphUltrafilter_exists :
    ∃ U : Ultrafilter ℝ, ∀ (p : MvPolynomial (Fin 2) ℝ), p ≠ 0 →
      ∀ᶠ x in U, MvPolynomial.eval ![x, Real.sin x] p ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty graphNonzeroSets (by
    intro sets hsets
    choose p hp hsp using fun s : sets ↦ hsets s.2
    let q : MvPolynomial (Fin 2) ℝ := ∏ s : sets, p s
    have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s _ ↦ hp s)
    obtain ⟨x, hx⟩ := polynomialGraph_nonzero q hq
    refine ⟨x, ?_⟩
    intro s hs
    have hxs : MvPolynomial.eval ![x, Real.sin x] (p ⟨s, hs⟩) ≠ 0 := by
      have hprod : ∏ s : sets, MvPolynomial.eval ![x, Real.sin x] (p s) ≠ 0 := by
        simpa only [q, map_prod] using hx
      exact Finset.prod_ne_zero_iff.mp hprod ⟨s, hs⟩ (Finset.mem_univ _)
    change x ∈ (⟨s, hs⟩ : sets).val
    rw [hsp ⟨s, hs⟩]
    exact hxs)
  exact ⟨U, fun p hp ↦ hU ⟨p, hp, rfl⟩⟩

private def graphUltrafilter : Ultrafilter ℝ := graphUltrafilter_exists.choose

private lemma graphUltrafilter_nonzero (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) :
    ∀ᶠ x in graphUltrafilter, MvPolynomial.eval ![x, Real.sin x] p ≠ 0 :=
  graphUltrafilter_exists.choose_spec p hp

private def GermField : Type := Germ (graphUltrafilter : Filter ℝ) ℝ

private instance : CommRing GermField :=
  inferInstanceAs (CommRing (Germ (graphUltrafilter : Filter ℝ) ℝ))

private instance : Nontrivial GermField :=
  inferInstanceAs (Nontrivial (Germ (graphUltrafilter : Filter ℝ) ℝ))

private instance : Algebra ℝ GermField :=
  inferInstanceAs (Algebra ℝ (Germ (graphUltrafilter : Filter ℝ) ℝ))

private instance germField : Field GermField := (show IsField GermField from {
  exists_pair_ne := exists_pair_ne GermField
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} ha ↦ by
    induction a using Germ.inductionOn with | h f =>
      refine ⟨Germ.ofFun (fun x ↦ (f x)⁻¹), Germ.coe_eq.mpr ?_⟩
      have hne : ∀ᶠ x in graphUltrafilter, f x ≠ 0 := by
        apply (Ultrafilter.eventually_not).mpr
        intro hf
        exact ha (Germ.coe_eq.mpr hf)
      filter_upwards [hne] with x hx
      exact mul_inv_cancel₀ hx }).toField

private def germX : GermField := Germ.ofFun id
private def germSin : GermField := Germ.ofFun Real.sin

private lemma germPair_eval (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![germX, germSin] p =
      Germ.ofFun (fun x : ℝ ↦ MvPolynomial.eval ![x, Real.sin x] p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x ↦ by simp)
  | add p q hp hq =>
    rw [map_add, hp, hq]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x ↦ by simp only [MvPolynomial.eval_add])
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, hp]
    have hi : ![germX, germSin] i = Germ.ofFun (fun x : ℝ ↦ ![x, Real.sin x] i) := by
      fin_cases i <;> rfl
    rw [hi]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x ↦ by
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X])

private lemma germPair_independent : AlgebraicIndependent ℝ ![germX, germSin] := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  have hzero := Germ.coe_eq.mp ((germPair_eval p).symm.trans hp)
  have hnot := graphUltrafilter_nonzero p hne
  exact (NeBot.ne inferInstance) (Filter.eventually_false_iff_eq_bot.mp
    ((hzero.and hnot).mono fun x hx ↦ hx.2 hx.1))

private lemma formallySmoothFieldExtension {F K : Type} [Field F] [Field K]
    [Algebra F K] [CharZero F] : Algebra.FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private abbrev CoordinateAlgebra := Algebra.adjoin ℝ (Set.range ![germX, germSin])
private abbrev CoordinateField := IntermediateField.adjoin ℝ (Set.range ![germX, germSin])

open scoped IntermediateField.algebraAdjoinAdjoin

private instance : CharZero GermField :=
  charZero_of_injective_algebraMap (algebraMap ℝ GermField).injective

private instance : IsScalarTower ℝ GermField GermField where
  smul_assoc r a b := by
    induction a, b using Germ.inductionOn₂ with | h a b =>
      apply Germ.coe_eq.mpr
      exact Filter.Eventually.of_forall (fun x ↦ mul_assoc r (a x) (b x))

private instance coordinateFormallySmooth : Algebra.FormallySmooth CoordinateAlgebra GermField := by
  have : Algebra.FormallySmooth CoordinateAlgebra CoordinateField :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors CoordinateAlgebra)
  have : Algebra.FormallySmooth CoordinateField GermField := formallySmoothFieldExtension
  exact Algebra.FormallySmooth.comp CoordinateAlgebra CoordinateField GermField

private def coordinateElement (i : Fin 2) : CoordinateAlgebra :=
  ⟨![germX, germSin] i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private def coordinateLift : CoordinateAlgebra →ₐ[ℝ] DualNumber GermField :=
  (MvPolynomial.aeval ![TrivSqZeroExt.inl germX, (germSin, (1 : GermField))]).comp
    germPair_independent.aevalEquiv.symm.toAlgHom

private lemma coordinateLift_element (i : Fin 2) :
    coordinateLift (coordinateElement i) =
      ![TrivSqZeroExt.inl germX, (germSin, (1 : GermField))] i := by
  have h : germPair_independent.aevalEquiv (MvPolynomial.X i) = coordinateElement i := by
    apply Subtype.ext
    simp [coordinateElement]
  rw [← h]
  simp [coordinateLift]

private lemma coordinateLift_fst (a : CoordinateAlgebra) : (coordinateLift a).fst = a.val := by
  have h : (TrivSqZeroExt.fstHom ℝ GermField GermField).comp
      (MvPolynomial.aeval ![TrivSqZeroExt.inl germX, (germSin, (1 : GermField))]) =
        MvPolynomial.aeval ![germX, germSin] := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases i <;> rfl
  change (TrivSqZeroExt.fstHom ℝ GermField GermField)
    (MvPolynomial.aeval ![TrivSqZeroExt.inl germX, (germSin, (1 : GermField))]
      (germPair_independent.aevalEquiv.symm a)) = a.val
  rw [← AlgHom.comp_apply, h]
  exact congrArg Subtype.val (germPair_independent.aevalEquiv.apply_symm_apply a)

private lemma algebraicLift_exists : ∃ α : GermField →ₐ[ℝ] DualNumber GermField,
    α germX = TrivSqZeroExt.inl germX ∧ (α germSin).snd = 1 := by
  let extensionAlgebra : Algebra CoordinateAlgebra (DualNumber GermField) :=
    coordinateLift.toRingHom.toAlgebra
  let _ : Algebra CoordinateAlgebra (DualNumber GermField) := extensionAlgebra
  let _ : SMul CoordinateAlgebra (DualNumber GermField) := extensionAlgebra.toSMul
  let _ : Module CoordinateAlgebra (DualNumber GermField) := extensionAlgebra.toModule
  let : IsScalarTower ℝ CoordinateAlgebra (DualNumber GermField) := {
    smul_assoc r a b := by
      change coordinateLift (r • a) * b = r • (coordinateLift a * b)
      rw [map_smul]
      apply TrivSqZeroExt.ext
      · change (r • (coordinateLift a).fst) * b.fst = r • ((coordinateLift a).fst * b.fst)
        exact smul_mul_assoc r _ _
      · change (r • (coordinateLift a).fst) * b.snd + (r • (coordinateLift a).snd) * b.fst =
          r • ((coordinateLift a).fst * b.snd + (coordinateLift a).snd * b.fst)
        rw [smul_add, smul_mul_assoc, smul_mul_assoc] }
  let first : DualNumber GermField →ₐ[CoordinateAlgebra] GermField :=
    { (TrivSqZeroExt.fstHom ℝ GermField GermField).toRingHom with
      commutes' := coordinateLift_fst }
  have hk : RingHom.ker first.toRingHom ^ 2 = ⊥ := by
    apply le_antisymm _ bot_le
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    change a * b = 0
    apply TrivSqZeroExt.ext <;> simp [ha, hb]
  let lift : GermField →ₐ[CoordinateAlgebra] DualNumber GermField :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id CoordinateAlgebra GermField)
      first TrivSqZeroExt.fst_surjective ⟨2, hk⟩
  have h (i : Fin 2) : lift (![germX, germSin] i) =
      ![TrivSqZeroExt.inl germX, (germSin, (1 : GermField))] i := by
    calc
      lift (![germX, germSin] i) =
          lift (algebraMap CoordinateAlgebra GermField (coordinateElement i)) := rfl
      _ = algebraMap CoordinateAlgebra (DualNumber GermField) (coordinateElement i) :=
        lift.commutes _
      _ = coordinateLift (coordinateElement i) := rfl
      _ = _ := coordinateLift_element i
  refine ⟨lift.restrictScalars ℝ, h 0, ?_⟩
  exact congrArg TrivSqZeroExt.snd (h 1)

private def algebraicLift : GermField →ₐ[ℝ] DualNumber GermField := algebraicLift_exists.choose

private lemma algebraicLift_X : algebraicLift germX = TrivSqZeroExt.inl germX :=
  algebraicLift_exists.choose_spec.1

private lemma algebraicLift_sin : (algebraicLift germSin).snd = 1 :=
  algebraicLift_exists.choose_spec.2

private def germDualAlgEquiv :
    Germ (graphUltrafilter : Filter ℝ) (DualNumber ℝ) ≃ₐ[ℝ] DualNumber GermField where
  toFun a := (Germ.map TrivSqZeroExt.fst a, Germ.map TrivSqZeroExt.snd a)
  invFun a := Germ.map₂ (fun r s : ℝ ↦ ((r, s) : DualNumber ℝ)) a.fst a.snd
  left_inv a := by induction a using Germ.inductionOn with | h a => rfl
  right_inv a := by
    rcases a with ⟨a, b⟩
    induction a, b using Germ.inductionOn₂ with | h a b => rfl
  map_add' a b := by induction a, b using Germ.inductionOn₂ with | h a b => rfl
  map_mul' a b := by induction a, b using Germ.inductionOn₂ with | h a b => rfl
  commutes' _ := rfl

private abbrev sourceRing := germRing (graphUltrafilter : Filter ℝ) real
private abbrev targetRing := germRing (graphUltrafilter : Filter ℝ) realDual

private def sourceAlgEquiv : sourceRing ≃ₐ[ℝ] GermField :=
  (germRingAlgEquiv (graphUltrafilter : Filter ℝ) real).trans
    (germCongrAlgEquiv (graphUltrafilter : Filter ℝ) realAlgEquiv (fun _ ↦ rfl) (fun _ ↦ rfl))

private def targetAlgEquiv : targetRing ≃ₐ[ℝ] DualNumber GermField :=
  (germRingAlgEquiv (graphUltrafilter : Filter ℝ) realDual).trans
    ((germCongrAlgEquiv (graphUltrafilter : Filter ℝ) realDualAlgEquiv
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans germDualAlgEquiv)

private def sourceCoordinate : sourceRing := sourceAlgEquiv.symm germX

private def zeroTangent : Hom sourceRing targetRing :=
  germMap (graphUltrafilter : Filter ℝ) (fromReal realDual)

private lemma zeroTangent_native (a : sourceRing) :
    targetAlgEquiv (zeroTangent a) = TrivSqZeroExt.inl (sourceAlgEquiv a) := by
  induction a using Germ.inductionOn with | h a =>
    apply TrivSqZeroExt.ext
    · rfl
    · change Germ.ofFun (fun x : ℝ ↦ (realDual.scalar (a x)).snd) = (0 : GermField)
      apply Germ.coe_eq.mpr
      exact Filter.Eventually.of_forall (fun x ↦ congrArg TrivSqZeroExt.snd (realDual_scalar (a x)))

private def sineOperation : SmoothOperation 1 :=
  ⟨fun x ↦ Real.sin (x 0),
    (Real.contDiff_sin.comp (SmoothOperation.proj 1 0).contMDiff.contDiff).contMDiff⟩

private def sourceRealIdentity : ℝ → real := fun r ↦ realAlgEquiv.symm r

private lemma sourceCoordinate_sine :
    sourceAlgEquiv (sourceRing.eval sineOperation (fun _ : Fin 1 ↦ sourceCoordinate)) =
      germSin := by
  have hx : sourceCoordinate = (Germ.ofFun sourceRealIdentity : sourceRing) :=
    (sourceAlgEquiv.symm_apply_eq).mpr rfl
  rw [hx]
  calc
    sourceAlgEquiv (sourceRing.eval sineOperation (fun _ : Fin 1 ↦ Germ.ofFun sourceRealIdentity)) =
        sourceAlgEquiv (Germ.ofFun (fun x ↦ real.eval sineOperation
          (fun _ : Fin 1 ↦ sourceRealIdentity x))) :=
      congrArg sourceAlgEquiv (germRing_eval_ofFun (graphUltrafilter : Filter ℝ) real
        sineOperation (fun _ : Fin 1 ↦ sourceRealIdentity))
    _ = germSin := rfl

private def badAlgebraHom : sourceRing →ₐ[ℝ] targetRing :=
  targetAlgEquiv.symm.toAlgHom.comp (algebraicLift.comp sourceAlgEquiv.toAlgHom)

private lemma badAlgebraHom_coordinate :
    badAlgebraHom sourceCoordinate = zeroTangent sourceCoordinate := by
  apply targetAlgEquiv.injective
  change targetAlgEquiv (targetAlgEquiv.symm (algebraicLift (sourceAlgEquiv sourceCoordinate))) = _
  rw [targetAlgEquiv.apply_symm_apply, zeroTangent_native]
  change algebraicLift (sourceAlgEquiv (sourceAlgEquiv.symm germX)) =
    TrivSqZeroExt.inl (sourceAlgEquiv (sourceAlgEquiv.symm germX))
  rw [sourceAlgEquiv.apply_symm_apply, algebraicLift_X]

private lemma badAlgebraHom_not_smooth :
    badAlgebraHom (sourceRing.eval sineOperation (fun _ : Fin 1 ↦ sourceCoordinate)) ≠
      targetRing.eval sineOperation (fun _ : Fin 1 ↦ badAlgebraHom sourceCoordinate) := by
  intro h
  rw [badAlgebraHom_coordinate] at h
  have hgood : targetRing.eval sineOperation (fun _ : Fin 1 ↦ zeroTangent sourceCoordinate) =
      zeroTangent (sourceRing.eval sineOperation (fun _ : Fin 1 ↦ sourceCoordinate)) :=
    (zeroTangent.map_eval sineOperation (fun _ : Fin 1 ↦ sourceCoordinate)).symm
  have hh := congrArg (fun a : targetRing ↦ (targetAlgEquiv a).snd) (h.trans hgood)
  change (targetAlgEquiv (targetAlgEquiv.symm
    (algebraicLift (sourceAlgEquiv (sourceRing.eval sineOperation
      (fun _ : Fin 1 ↦ sourceCoordinate)))))).snd =
        (targetAlgEquiv (zeroTangent (sourceRing.eval sineOperation
          (fun _ : Fin 1 ↦ sourceCoordinate)))).snd at hh
  rw [targetAlgEquiv.apply_symm_apply, sourceCoordinate_sine, algebraicLift_sin,
    zeroTangent_native] at hh
  exact one_ne_zero hh

-- This is a semantic counterexample: the failure is proved for a constructed algebra map.
example : ∃ (R S : CInfinityRing.{0}) (α : R →ₐ[ℝ] S) (f : SmoothOperation 1) (a : Fin 1 → R),
    α (R.eval f a) ≠ S.eval f (fun i ↦ α (a i)) :=
  ⟨sourceRing, targetRing, badAlgebraHom, sineOperation, (fun _ ↦ sourceCoordinate),
    badAlgebraHom_not_smooth⟩

example (h : Hom sourceRing targetRing) : h.toAlgHom ≠ badAlgebraHom := by
  intro hh
  have he (x : sourceRing) : h x = badAlgebraHom x := DFunLike.congr_fun hh x
  have hp := h.map_eval sineOperation (fun _ : Fin 1 ↦ sourceCoordinate)
  change h (sourceRing.eval sineOperation (fun _ : Fin 1 ↦ sourceCoordinate)) =
    targetRing.eval sineOperation (fun _ : Fin 1 ↦ h sourceCoordinate) at hp
  simp_rw [he] at hp
  exact badAlgebraHom_not_smooth hp

#print axioms badAlgebraHom_not_smooth

#lint- only unusedArguments simpNF

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.NonSmoothTests
