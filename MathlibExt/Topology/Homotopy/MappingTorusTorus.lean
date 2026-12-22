/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.MappingTorusPresentation
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic

/-! # The winding presentation for a mapping torus with torus fiber -/
noncomputable section
open Set Function FundamentalGroup CategoryTheory
open scoped commutatorElement
namespace MappingTorusPresentation.TorusFiber
local notation "C₁" => UnitAddCircle
local notation "T" => UnitAddCircle × UnitAddCircle
local notation "Z" => Multiplicative ℤ
private def readLoop : FundamentalGroup T 0 ≃* (FundamentalGroup C₁ 0 × FundamentalGroup C₁ 0) where
  toFun g := (map ContinuousMap.fst 0 g, map ContinuousMap.snd 0 g)
  invFun g := fromPath (Path.Homotopic.prod g.1.asHom g.2.asHom)
  left_inv g := End.ext (Path.Homotopic.prod_projLeft_projRight g.asHom)
  right_inv g := Prod.ext (End.ext (Path.Homotopic.projLeft_prod g.1.asHom g.2.asHom))
    (End.ext (Path.Homotopic.projRight_prod g.1.asHom g.2.asHom))
  map_mul' g h := Prod.ext (map_mul _ g h) (map_mul _ g h)
private def coords :=
  readLoop.trans (MulEquiv.prodCongr
    (AddCircle.windingNumberIso (p := 1) 0) (AddCircle.windingNumberIso (p := 1) 0))
@[expose]
public def coordTurn (i : Bool) : Path (0 : T) 0 := by
  let p : Path (0 : C₁) 0 := (AddCircle.zsmulLoop (1 : ℝ) 0 1).cast (by simp) (by simp)
  exact if i then (Path.refl 0).prod p else p.prod (Path.refl 0)
private def basis (i : Bool) : Z × Z := if i then (1, .ofAdd 1) else (.ofAdd 1, 1)
private lemma read_turn (i : Bool) : coords (fromPath (.mk (coordTurn i))) = basis i := by
  let a : ((0 : ℝ) : C₁) = 0 := by simp
  let p : Path (0 : C₁) 0 := (AddCircle.zsmulLoop (1 : ℝ) 0 1).cast a.symm a.symm
  have c (x y : C₁) (e : x = y) (q : Path x x) : AddCircle.windingNumber (fromPath (.mk
    (q.cast e.symm e.symm))) = AddCircle.windingNumber (fromPath (.mk q)) := by subst y; rfl
  have n : AddCircle.windingNumberIso (p := 1) 0 (fromPath (.mk p)) = Multiplicative.ofAdd 1 :=
    (c _ _ a _).trans (AddCircle.windingNumber_zsmulLoop (p := 1) 0 1)
  have z : AddCircle.windingNumberIso (p := 1) 0 (fromPath (.mk (Path.refl 0))) = 1 := map_one _
  cases i <;> apply Prod.ext <;> first | exact n | exact z
public theorem coordinate_windings (i : Bool) :
    (AddCircle.windingNumber (map ContinuousMap.fst 0 (fromPath (.mk (coordTurn i)))),
      AddCircle.windingNumber (map ContinuousMap.snd 0 (fromPath (.mk (coordTurn i))))) =
      if i then (0, 1) else (1, 0) := by
  cases i <;> exact congrArg (fun z : Z × Z ↦ (z.1.toAdd, z.2.toAdd)) (read_turn _)

@[expose]
public def fiberRel : Set (FreeGroup Bool) := {⁅FreeGroup.of false, FreeGroup.of true⁆}
private lemma basis_ok : ∀ r ∈ fiberRel, FreeGroup.lift basis r = 1 := by
  intro r hr; obtain rfl : r = ⁅FreeGroup.of false, FreeGroup.of true⁆ :=
    Set.mem_singleton_iff.mp hr
  rw [map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm ..)
private def intBasis : PresentedGroup fiberRel ≃* Z × Z := by
  have h := basis_ok
  let A := PresentedGroup.toGroup h
  let a : PresentedGroup fiberRel := PresentedGroup.of false
  let b : PresentedGroup fiberRel := PresentedGroup.of true
  have commute : Commute a b := by
    have e := PresentedGroup.one_of_mem (rels := fiberRel)
      (mem_singleton ⁅FreeGroup.of false, FreeGroup.of true⁆)
    rw [map_commutatorElement] at e; exact commutatorElement_eq_one_iff_commute.mp e
  let B : (Z × Z) →* PresentedGroup fiberRel :=
    { toFun := fun x ↦ a ^ x.1.toAdd * b ^ x.2.toAdd
      map_one' := by change a ^ (0 : ℤ) * b ^ (0 : ℤ) = 1; simp
      map_mul' := by
        intro x y; change a ^ (x.1.toAdd + y.1.toAdd) * b ^ (x.2.toAdd + y.2.toAdd) = _
        rw [zpow_add, zpow_add]; have e := ((commute.zpow_zpow y.1.toAdd x.2.toAdd).eq)
        calc _ = a ^ x.1.toAdd * (a ^ y.1.toAdd * b ^ x.2.toAdd) * b ^ y.2.toAdd := by group
             _ = _ := by rw [e]; group }
  have bmark (i) : B (basis i) = PresentedGroup.of i := by cases i <;> simp [B, basis, a, b]
  have aMark (i) : A (PresentedGroup.of i) = basis i := PresentedGroup.toGroup.of h
  refine MonoidHom.toMulEquiv A B ?_ ?_
  · apply PresentedGroup.ext; intro i; exact (congrArg B (aMark i)).trans (bmark i)
  · ext1 x; change A (a ^ x.1.toAdd * b ^ x.2.toAdd) = x
    rw [map_mul, map_zpow, map_zpow]
    change A (PresentedGroup.of false) ^ _ * A (PresentedGroup.of true) ^ _ = _
    rw [aMark, aMark]; apply Prod.ext
    · change x.1.toAdd * (1 : ℤ) + x.2.toAdd * 0 = x.1.toAdd; simp
    · change x.1.toAdd * (0 : ℤ) + x.2.toAdd * 1 = x.2.toAdd; simp
private lemma intBasis_gen (i : Bool) : intBasis (PresentedGroup.of i) = basis i :=
  PresentedGroup.toGroup.of basis_ok
@[expose]
public def windingWord (f : C(T, T)) (hf : f 0 = 0) (i : Bool) : FreeGroup Bool :=
  let g := mapOfEq f hf (fromPath (.mk (coordTurn i)))
  FreeGroup.of false ^ AddCircle.windingNumber (map ContinuousMap.fst 0 g) *
    FreeGroup.of true ^ AddCircle.windingNumber (map ContinuousMap.snd 0 g)

/-- **The mapping torus of a based self-map of the two-torus has a winding presentation.**
The generators are the two coordinate turns $a,b$ in the time-one torus and the loop $t$
from time one to time zero at the origin. The relations are $ab=ba$ and
$tct^{-1}=a^m b^n$ for $c=a,b$, where $m,n$ are the two coordinate winding numbers of
$f(c)$. There is no determinant or invertibility condition.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. The explicit loop markings are derived here. -/
public theorem torus (f : C(T, T)) (hf : f 0 = 0) :
    ∃ E : PresentedGroup (relators fiberRel (windingWord f hf)) ≃* FundamentalGroup _ (fiber f 0),
      E (.of none) = stable f 0 hf ∧ ∀ i, E (.of (some i)) = map (fiber f) 0 (fromPath (.mk
        (coordTurn i))) := by
  let e := intBasis.trans coords.symm
  have mark (i) : e (PresentedGroup.of i) = fromPath (.mk (coordTurn i)) :=
    (congrArg coords.symm ((intBasis_gen i).trans (read_turn i).symm)).trans
      (coords.symm_apply_apply _)
  obtain ⟨E, t, g⟩ := presentation f 0 hf fiberRel e (windingWord f hf) (fun i ↦ by
    rw [mark]; apply coords.injective; change coords (coords.symm _) = _
    rw [coords.apply_symm_apply]
    let J := intBasis.toMonoidHom.comp (PresentedGroup.mk fiberRel)
    let v := coords (mapOfEq f hf (fromPath (.mk (coordTurn i))))
    change J (FreeGroup.of false ^ v.1.toAdd * FreeGroup.of true ^ v.2.toAdd) = v
    rw [map_mul, map_zpow, map_zpow]
    change intBasis (PresentedGroup.of false) ^ _ * intBasis (PresentedGroup.of true) ^ _ = _
    rw [intBasis_gen, intBasis_gen]; apply Prod.ext
    · change v.1.toAdd * (1 : ℤ) + v.2.toAdd * 0 = v.1.toAdd; simp
    · change v.1.toAdd * (0 : ℤ) + v.2.toAdd * 1 = v.2.toAdd; simp)
  exact ⟨E, t, fun i ↦ (g i).trans (congrArg (map (fiber f) 0) (mark i))⟩

end MappingTorusPresentation.TorusFiber
end
