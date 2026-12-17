/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ValuativeTropicalization

import Mathlib.RingTheory.Flat.TorsionFree
import MathlibExt.RingTheory.Valuation.FlatFiniteTypeLifting

/-!
# Lifting points of a translated initial degeneration

The contraction defining `initialIdeal` gives a flat algebra over the valuation ring: it embeds
into the generic fibre, so it is torsion-free. Lift the prescribed residue point of that algebra,
then evaluate Laurent monomials after undoing the translation by the given torus point.
Completeness and nontriviality are part of the stated tropical lifting theorem; the algebraic
lifting argument works over any valuation ring with algebraically closed fraction field.

Reference: W. Gubler, *A guide to tropicalizations*, Propositions 4.14 and 11.5.
-/

namespace WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted

open MathlibExt.AlgebraicGeometry.ValuativeTropicalization

noncomputable section

variable {K : Type} [Field K] [Valued K NNReal] {n : ℕ}

private abbrev VR := ↥(valuationRing (K := K))

private theorem embedSingle (t : Fin n → Kˣ) (m : CharacterLattice n) (a : VR (K := K)) :
    integralEmbedding t (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single m
      ((a : K) * (characterEval (fun i => (t i)⁻¹) (Multiplicative.ofAdd m) : K)) := by
  simp [integralEmbedding, scale, scaledMonomials]
  rfl

private def intMap (t : Fin n → Kˣ) : CoordinateRing (VR (K := K)) n →ₐ[VR (K := K)]
    CoordinateRing K n where
  __ := integralEmbedding t
  commutes' r := by
    change integralEmbedding t (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 (r : K)
    simp [embedSingle, characterEval]

private theorem multiple (t : Fin n → Kˣ) (f : CoordinateRing K n) :
    ∃ d : VR (K := K), d ≠ 0 ∧ ∃ g, intMap t g = (d : K) • f := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha, f', hf'⟩ := hf
    obtain ⟨b, hb, g', hg'⟩ := hg
    refine ⟨a * b, mul_ne_zero ha hb, b • f' + a • g', ?_⟩
    rw [map_add, map_smul, map_smul, hf', hg']
    change (b : K) • ((a : K) • f) + (a : K) • ((b : K) • g) = ((a : K) * (b : K)) • (f + g)
    rw [smul_smul, smul_smul, smul_add, mul_comm (b : K)]
  | single m r =>
    let w := (characterEval (fun i => (t i)⁻¹) (Multiplicative.ofAdd m) : Kˣ)
    obtain ⟨a, d, hd, he⟩ := IsFractionRing.div_surjective (A := VR (K := K)) (r / (w : K))
    have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hdK : (d : K) ≠ 0 := fun h => hd' (Subtype.ext h)
    refine ⟨d, hd', AddMonoidAlgebra.single m a, ?_⟩
    change integralEmbedding t _ = _
    rw [embedSingle, AddMonoidAlgebra.smul_single]
    apply congrArg (AddMonoidAlgebra.single m)
    change (a : K) * (w : K) = (d : K) * r
    exact ((div_eq_div_iff hdK w.ne_zero).mp he).trans (mul_comm _ _)

private theorem modelFlat (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ) :
    Module.Flat (VR (K := K)) (CoordinateRing (VR (K := K)) n ⧸ I.comap (integralEmbedding t)) := by
  let R := VR (K := K)
  let B := CoordinateRing R n ⧸ I.comap (integralEmbedding t)
  let T := CoordinateRing K n ⧸ I
  let f : B →ₐ[R] T := Ideal.quotientMapₐ I (intMap t) le_rfl
  have hi : Function.Injective f := Ideal.quotientMap_injective
  have : Module.IsTorsionFree R T := Module.IsTorsionFree.trans K
  have ht : Module.IsTorsionFree R B := Function.Injective.moduleIsTorsionFree (R := R) f hi
    (fun r m => map_smul f r m)
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp ht)

private def twistedEval (t : Fin n → Kˣ)
    (s : CoordinateRing (VR (K := K)) n →ₐ[VR (K := K)] VR (K := K)) :
    CoordinateRing K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K _ (((Units.coeHom K).comp (characterEval t)) *
    (((algebraMap (VR (K := K)) K).comp s.toRingHom).toMonoidHom.comp
      (AddMonoidAlgebra.of (VR (K := K)) (CharacterLattice n))))

private theorem twistedSingle (t : Fin n → Kˣ)
    (s : CoordinateRing (VR (K := K)) n →ₐ[VR (K := K)] VR (K := K))
    (m : CharacterLattice n) (a : K) :
    twistedEval t s (AddMonoidAlgebra.single m a) =
      a * (characterEval t (Multiplicative.ofAdd m) : K) *
        (s (AddMonoidAlgebra.single m 1) : K) := by
  simp [twistedEval, AddMonoidAlgebra.of_apply, mul_assoc]

private theorem evalEmbed (t : Fin n → Kˣ)
    (s : CoordinateRing (VR (K := K)) n →ₐ[VR (K := K)] VR (K := K))
    (f : CoordinateRing (VR (K := K)) n) :
    twistedEval t s (integralEmbedding t f) = (s f : K) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single m a =>
    rw [embedSingle, twistedSingle]
    have invchar : characterEval (fun i => (t i)⁻¹) (Multiplicative.ofAdd m) =
        (characterEval t (Multiplicative.ofAdd m))⁻¹ := by
      simp [characterEval, Finset.prod_inv_distrib]
    rw [invchar, Units.val_inv_eq_inv_val]
    have hw := (characterEval t (Multiplicative.ofAdd m)).ne_zero
    rw [mul_assoc (a : K), inv_mul_cancel₀ hw, mul_one]
    have he : AddMonoidAlgebra.single m a = a •
        (AddMonoidAlgebra.single m 1 : CoordinateRing (VR (K := K)) n) := by simp
    rw [he, map_smul]
    rfl

private def generalLift [IsAlgClosed K] (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ)
    (p : Point (initialIdeal I t) (Residue (K := K))) : InitialPointLift I t p := by
  classical
  let R := VR (K := K)
  let A := CoordinateRing R n
  let J := I.comap (integralEmbedding t)
  let B := A ⧸ J
  let red : A →ₐ[R] Residue (K := K) :=
    { p.hom.toRingHom.comp (reduction (K := K)) with
      commutes' := fun r => by
        change p.hom (reduction (K := K) (AddMonoidAlgebra.single 0 r)) = _
        rw [reduction, AddMonoidAlgebra.mapRingHom_single]
        exact p.hom.commutes _ }
  let b : B →ₐ[R] Residue (K := K) := Ideal.Quotient.liftₐ J red
    (fun _ hf => p.annihilates (Ideal.mem_map_of_mem _ hf))
  have : Module.Flat R B := modelFlat I t
  have : Algebra.FiniteType R A := AddMonoidAlgebra.finiteType_iff_group_fg.mpr
    (inferInstanceAs (AddGroup.FG (Fin n → ℤ)))
  let e := ValuationRing.exists_algHom_lift_residue_of_flat_of_finiteType R K B b
  let s := e.choose.comp (Ideal.Quotient.mkₐ R J)
  let x := twistedEval t s
  -- A nonzero scalar multiple of every Laurent polynomial has an integral representative.
  have hx : I ≤ RingHom.ker x.toRingHom := by
    intro f hf
    obtain ⟨d, hd, g, he⟩ := multiple t f
    have hg : g ∈ J := by
      change intMap t g ∈ I
      rw [he]
      exact I.smul_of_tower_mem (d : K) hf
    have hs : s g = 0 := by
      change e.choose (Ideal.Quotient.mk J g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
    have h := evalEmbed t s g
    change x (intMap t g) = (s g : K) at h
    rw [he, map_smul, hs] at h
    exact (smul_eq_zero.mp h).resolve_left (fun hd' => hd (Subtype.ext hd'))
  let u : Fin n → Rˣ := fun i =>
    (characterUnit R n (coordinateExponent i)).map s.toRingHom.toMonoidHom
  refine ⟨⟨x, hx⟩, u, fun i => Units.ext ?_, fun i => Units.ext ?_⟩
  · change x (AddMonoidAlgebra.single (coordinateExponent i) 1) =
      (t i : K) * (s (AddMonoidAlgebra.single (coordinateExponent i) 1) : K)
    rw [show x = twistedEval t s from rfl, twistedSingle]
    simp [characterEval, coordinateExponent, Pi.single_apply, apply_ite, Finset.prod_ite_eq']
  · let m := coordinateExponent i
    have h := e.choose_spec (Ideal.Quotient.mk J (AddMonoidAlgebra.single m 1))
    change IsLocalRing.residue R (s (AddMonoidAlgebra.single m 1)) =
      p.hom (AddMonoidAlgebra.single m 1)
    change IsLocalRing.residue R (s (AddMonoidAlgebra.single m 1)) =
      p.hom (reduction (K := K) (AddMonoidAlgebra.single m 1)) at h
    simpa [reduction] using h

-- Completeness is retained from the statement; the flat algebra lifting theorem does not need it.
/-- Tropical lifting: let $K$ be a complete, algebraically closed field with a nontrivial
valuation $v$ with values in $ℝ_{≥0}$, $I$ an ideal of the Laurent polynomial ring
$K[\mathbb{Z}^n]$ and $t ∈ (K^×)^n$. For every point $p$ of the initial degeneration
$\mathrm{in}_t(I)$ with coordinates in the residue field of $v$: a point $x$ of $V(I)$ with
coordinates in $K$ and units $u_i$ of the valuation ring such that $x_i = t_i u_i$ and the
residue of $u_i$ is $p_i$ for every $i$ (`InitialPointLift`). -/
public noncomputable def initialPointLift {K : Type} [Field K] [Valued K NNReal]
    [_complete : CompleteSpace K] [IsAlgClosed K]
    (_nontrivial : (Valued.v : Valuation K NNReal).IsNontrivial) {n : ℕ}
    (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ)
    (p : Point (initialIdeal I t) (Residue (K := K))) : InitialPointLift I t p :=
  generalLift I t p

end

end WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted
