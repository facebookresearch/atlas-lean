/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting cyclic matrices with a given characteristic polynomial

A cyclic matrix together with a cyclic vector gives coordinates on the quotient by the
characteristic polynomial: a polynomial is sent to its value on that vector. In these
coordinates the matrix acts by multiplication by the residue of `X`. Changing the cyclic
vector corresponds to choosing a unit of the quotient.
-/

namespace Matrix.CyclicCount

open Polynomial Module

variable {K : Type*} [Field K] {n : ℕ}

private abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
private abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
private abbrev Cyc (A : Mat K n) (v : Vec K n) :=
  Function.Surjective (fun p : K[X] => (aeval A.toLin' p) v)
private abbrev Class (f : K[X]) (n : ℕ) :=
  {A : Mat K n // A.charpoly = f ∧ ∃ v : Vec K n, Cyc A v}
private abbrev Chart (f : K[X]) (n : ℕ) := AdjoinRoot f ≃ₗ[K] Vec K n

private noncomputable abbrev model (f : K[X]) :=
  Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)

private noncomputable def matrixOf {f : K[X]} (e : Chart f n) : Mat K n :=
  (e.conj (model f)).toMatrix'

private theorem eval_chart {f : K[X]} (e : Chart f n) (p : K[X]) (x : AdjoinRoot f) :
    (aeval (matrixOf e).toLin' p) (e x) = e (AdjoinRoot.mk f p * x) := by
  have hop : (matrixOf e).toLin' = e.conjAlgEquiv K (model f) := by
    rw [matrixOf, Matrix.toLin'_toMatrix']; rfl
  rw [hop, aeval_algHom_apply, LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change e ((aeval (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)) p) x) = _
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
  rfl

private theorem charpoly_chart {f : K[X]} (hf : f.Monic) (e : Chart f n) :
    (matrixOf e).charpoly = f := by
  let _ := hf.finite_adjoinRoot
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  have h := charpoly_leftMulMatrix pb
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf] at h
  rw [← Matrix.charpoly_toLin', matrixOf, Matrix.toLin'_toMatrix', LinearEquiv.charpoly_conj]
  exact h

private theorem cyclic_chart {f : K[X]} (e : Chart f n) : Cyc (matrixOf e) (e 1) := by
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  induction x using AdjoinRoot.induction_on with
  | ih p => exact ⟨p, (eval_chart e p 1).trans (by rw [mul_one])⟩

/-- Cayley–Hamilton lets the evaluation representation factor through the quotient by `f`. -/
private noncomputable def action {f : K[X]} (A : Mat K n) (hf : A.charpoly = f) :
    AdjoinRoot f →ₐ[K] End K (Vec K n) :=
  Ideal.Quotient.liftₐ _ (aeval A.toLin') (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, ← hf, ← A.charpoly_toLin', A.toLin'.aeval_self_charpoly, zero_mul])

private theorem action_mk {f : K[X]} (A : Mat K n) (hf : A.charpoly = f) (p : K[X]) :
    action A hf (AdjoinRoot.mk f p) = aeval A.toLin' p := rfl

private noncomputable def evaluate {f : K[X]} (A : Mat K n) (hf : A.charpoly = f) (v : Vec K n) :
    AdjoinRoot f →ₗ[K] Vec K n :=
  (LinearMap.applyₗ (R := K) v).comp (action A hf).toLinearMap

private theorem exists_chart {f : K[X]} (hf : f.Monic) (hn : f.natDegree = n) (A : Mat K n)
    (hc : A.charpoly = f) (v : Vec K n) (hv : Cyc A v) :
    ∃ e : Chart f n, matrixOf e = A ∧ e 1 = v := by
  let _ := hf.finite_adjoinRoot
  let F := evaluate A hc v
  have hsur : Function.Surjective F := by
    intro w; obtain ⟨p, hp⟩ := hv w; exact ⟨AdjoinRoot.mk f p, hp⟩
  have hd : finrank K (AdjoinRoot f) = finrank K (Vec K n) := by
    change finrank K (K[X] ⧸ Ideal.span {f}) = finrank K (Fin n → K)
    rw [finrank_quotient_span_eq_natDegree, finrank_fin_fun, hn]
  let e := LinearEquiv.ofBijective F
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsur, hsur⟩
  refine ⟨e, Matrix.toLin'.injective ?_, ?_⟩
  · rw [matrixOf, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change (action A hc (AdjoinRoot.root f * x)) v = A.toLin' ((action A hc x) v)
    rw [map_mul]
    change (action A hc (AdjoinRoot.mk f X)) _ = _
    rw [action_mk, aeval_X]
  · change (action A hc 1) v = v
    rw [map_one]; rfl

private theorem chart_ext {f : K[X]} {e d : Chart f n} (hA : matrixOf e = matrixOf d)
    (hv : e 1 = d 1) : e = d := by
  apply LinearEquiv.ext
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    have he := eval_chart e p 1
    have hd := eval_chart d p 1
    rw [mul_one, hA, hv] at he
    rw [mul_one] at hd
    exact he.symm.trans hd

private noncomputable def pairEquiv {f : K[X]} (hf : f.Monic) (hn : f.natDegree = n) :
    Chart f n ≃ Σ A : Class f n, {v // Cyc A.val v} := by
  let tag (e : Chart f n) : Σ A : Class f n, {v // Cyc A.val v} :=
    ⟨⟨matrixOf e, charpoly_chart hf e, e 1, cyclic_chart e⟩, ⟨e 1, cyclic_chart e⟩⟩
  apply Equiv.ofBijective tag
  constructor
  · intro e d h
    exact chart_ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)
  · rintro ⟨⟨A, hA, _⟩, ⟨v, hv⟩⟩
    obtain ⟨e, rfl, rfl⟩ := exists_chart hf hn A hA v hv
    exact ⟨e, rfl⟩

private theorem cyclic_iff_unit {f : K[X]} (e : Chart f n) (x : AdjoinRoot f) :
    Cyc (matrixOf e) (e x) ↔ IsUnit x := by
  constructor
  · intro hv
    obtain ⟨p, hp⟩ := hv (e 1)
    change (aeval (matrixOf e).toLin' p) (e x) = e 1 at hp
    rw [eval_chart, e.injective.eq_iff] at hp
    exact isUnit_iff_exists_inv'.mpr ⟨AdjoinRoot.mk f p, hp⟩
  · rintro ⟨u, rfl⟩ w
    obtain ⟨y, rfl⟩ := e.surjective w
    obtain ⟨p, hp⟩ : ∃ p, AdjoinRoot.mk f p = y * ↑u⁻¹ :=
      AdjoinRoot.induction_on f (C := fun z => ∃ p, AdjoinRoot.mk f p = z) (y * ↑u⁻¹)
        (fun p => ⟨p, rfl⟩)
    refine ⟨p, (eval_chart e p (u : AdjoinRoot f)).trans ?_⟩
    rw [hp, mul_assoc, Units.inv_mul, mul_one]

private noncomputable def vectorEquiv {f : K[X]} (hf : f.Monic) (hn : f.natDegree = n)
    (A : Class f n) : (AdjoinRoot f)ˣ ≃ {v // Cyc A.val v} := by
  classical
  let v := Classical.choose A.prop.2
  have hv : Cyc A.val v := Classical.choose_spec A.prop.2
  -- Choose coordinates taking 1 to one cyclic vector of A.
  let e := Classical.choose (exists_chart hf hn A.val A.prop.1 v hv)
  have he := (Classical.choose_spec (exists_chart hf hn A.val A.prop.1 v hv)).1
  let tag (u : (AdjoinRoot f)ˣ) : {w // Cyc A.val w} :=
    ⟨e (u : AdjoinRoot f), he ▸ (cyclic_iff_unit e _).mpr u.isUnit⟩
  apply Equiv.ofBijective tag
  constructor
  · intro u z h
    exact Units.ext (e.injective (congrArg Subtype.val h))
  · rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := e.surjective w
    rw [← he] at hw
    obtain ⟨u, rfl⟩ := (cyclic_iff_unit e x).mp hw
    exact ⟨u, rfl⟩

private theorem card_chart {f : K[X]} (hf : f.Monic) (hn : f.natDegree = n) :
    Nat.card (Chart f n) = Nat.card (GL (Fin n) K) := by
  let _ := hf.finite_adjoinRoot
  have h : finrank K (AdjoinRoot f) = n := finrank_quotient_span_eq_natDegree.trans hn
  let b := (finBasisOfFinrankEq K (AdjoinRoot f) h).equivFun
  let e : Chart f n ≃ (Vec K n ≃ₗ[K] Vec K n) := {
    toFun := fun d => b.symm.trans d
    invFun := fun d => b.trans d
    left_inv := fun _ => LinearEquiv.ext fun _ => by simp
    right_inv := fun _ => LinearEquiv.ext fun _ => by simp }
  let g := Matrix.GeneralLinearGroup.toLin (R := K) (n := Fin n) |>.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Vec K n))
  exact Nat.card_congr (e.trans g.toEquiv.symm)

end Matrix.CyclicCount

namespace Matrix

open Polynomial Module CyclicCount

/-- **Cyclic matrices with prescribed characteristic polynomial.** Let $f$ be monic of degree $n$
over a finite field $K$. Among all $n$-by-$n$ matrices over $K$, the number with characteristic
polynomial $f$ and a cyclic vector is

$$\frac{|\mathrm{GL}_n(K)|}{|(K[X]/(f))^\times|}.$$

Here $v$ is cyclic if every vector is $p(A)v$ for some polynomial $p$. Repeated irreducible
factors and $f(0)=0$ are allowed.

Source: S. Brown, C. E. Praeger and M. Giudici, *Proportions of Cyclic Matrices in Maximal
Reducible Matrix Groups and Algebras*, 2011 preprint,
[arXiv:1105.4078v1](https://arxiv.org/pdf/1105.4078v1), Corollary 2.6, p. 7, and §3.2, p. 12,
display before Definition 3.5. They give one conjugacy class per monic polynomial and its size
as the group order divided by the centralizer order. The quotient-unit denominator is derived
here, including the case $n=0$. -/
public theorem natCard_cyclic_charpoly (K : Type*) [Field K] [Finite K] (n : ℕ) (f : K[X])
    (hf : f.Monic) (hn : f.natDegree = n) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.charpoly = f ∧
      ∃ v : Fin n → K, Function.Surjective (fun p : K[X] => (aeval A.toLin' p) v)} =
      Nat.card (GL (Fin n) K) / Nat.card (AdjoinRoot f)ˣ := by
  classical
  let _ := hf.finite_adjoinRoot
  have : _root_.Finite (AdjoinRoot f) := Module.finite_of_finite K
  have e := (pairEquiv hf hn).trans (Equiv.sigmaCongrRight (fun A => (vectorEquiv hf hn A).symm))
  have h := Nat.card_congr (e.trans (Equiv.sigmaEquivProd (Class f n) (AdjoinRoot f)ˣ))
  rw [card_chart hf hn, Nat.card_prod] at h
  rw [h, Nat.mul_div_cancel _ (Nat.card_pos (α := (AdjoinRoot f)ˣ))]

end Matrix
