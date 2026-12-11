/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# The mapping cylinder

Moving up the interval in the mapping cylinder of a map gives a deformation retraction onto
its target. The composite of the bottom inclusion and the retraction is the original map.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  Chapter 0, pp. 2–3, proof of Corollary 0.21, p. 17, and Proposition A.17, p. 532. Page numbers
  here are those of that edition.
-/

@[expose] public section

open Topology
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- **Mapping cylinder.** For a continuous map $f:X\to Y$, its mapping cylinder $M_f$ is the
quotient of $(X\times[0,1])\sqcup Y$ identifying $(x,1)$ with $f(x)$ for each $x\in X$, with the
quotient topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, p. 2. -/
abbrev MappingCylinder := Quot (fun a b : (X × I) ⊕ Y ↦
  ∃ x : X, a = .inl (x, 1) ∧ b = .inr (f x))

namespace MappingCylinder

/-- **Cylinder map.** The map from $X\times[0,1]$ sends $(x,s)$ to its class in $M_f$ for
$f:X\to Y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, p. 2. -/
def cylinder : C(X × I, MappingCylinder f) :=
  ⟨fun p ↦ Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

/-- **Target inclusion.** For $f:X\to Y$, send $y\in Y$ to its class in $M_f$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, p. 2. -/
def target : C(Y, MappingCylinder f) :=
  ⟨fun y ↦ Quot.mk _ (.inr y), continuous_quot_mk.comp continuous_inr⟩

/-- **Bottom inclusion.** For $f:X\to Y$, send $x\in X$ to the class of $(x,0)$ in $M_f$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, p. 2. -/
def source : C(X, MappingCylinder f) :=
  (cylinder f).comp ⟨fun x ↦ (x, 0), continuous_id.prodMk continuous_const⟩

@[simp] theorem cylinder_one (x : X) : cylinder f (x, 1) = target f (f x) :=
  Quot.sound ⟨x, rfl, rfl⟩

/-- **Retraction to the target.** For $f:X\to Y$, the map $M_f\to Y$ takes the class of $(x,s)$
to $f(x)$ and the class of $y$ to $y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, pp. 2–3. -/
def retract : C(MappingCylinder f, Y) where
  toFun := Quot.lift (Sum.elim (f ∘ Prod.fst) id) (by rintro _ _ ⟨x, rfl, rfl⟩; rfl)
  continuous_toFun := continuous_quot_lift _ ((f.continuous.comp continuous_fst).sumElim
    continuous_id)

@[simp] theorem retract_cylinder (p : X × I) : retract f (cylinder f p) = f p.1 := rfl

@[simp] theorem retract_target (y : Y) : retract f (target f y) = y := rfl

/-- **Sliding the cylinder onto its target.** For $f:X\to Y$ let $j:Y\to M_f$ be the target
inclusion and $r:M_f\to Y$ the retraction. The homotopy from the identity to $j\circ r$ fixes
$j(Y)$ pointwise and moves $[(x,s)]$ to $[(x,(1-t)s+t)]$ at time $t$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, pp. 2–3. -/
def deformation : (ContinuousMap.id (MappingCylinder f)).HomotopyRel
    ((target f).comp (retract f)) (Set.range (target f)) where
  toFun p := Quot.lift (Sum.elim
    (fun z : X × I ↦ cylinder f (z.1, Set.Icc.convexComb z.2 1 p.1)) (target f))
    (by rintro _ _ ⟨x, rfl, rfl⟩; simp) p.2
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := _) |>.prodMap_right (K := I)).continuous_iff.mpr
    let L : I × (X × I) → MappingCylinder f := fun p ↦
      cylinder f (p.2.1, Set.Icc.convexComb p.2.2 1 p.1)
    have hL : Continuous L := (cylinder f).continuous.comp (continuous_snd.fst.prodMk
      (Set.Icc.continuous_convexComb_prod.comp (continuous_snd.snd.prodMk
        (continuous_const.prodMk continuous_fst))))
    have hR : Continuous (fun p : I × Y ↦ target f p.2) := (target f).continuous.comp continuous_snd
    convert (hL.sumElim hR).comp Homeomorph.prodSumDistrib.continuous using 1
    funext ⟨t, a⟩; cases a <;> rfl
  map_zero_left := by
    rintro ⟨p | y⟩
    · change cylinder f (p.1, Set.Icc.convexComb p.2 1 0) = cylinder f p
      simp
    · rfl
  map_one_left := by
    rintro ⟨p | y⟩
    · change cylinder f (p.1, Set.Icc.convexComb p.2 1 1) = target f (f p.1)
      simp
    · rfl
  prop' := by rintro t _ ⟨y, rfl⟩; rfl

/-- **The mapping cylinder deformation retracts onto its target.** Let $f:X\to Y$ be continuous,
$i:X\to M_f$ the inclusion at height $0$, and $j:Y\to M_f$ the inclusion of the target. Then $j$
embeds $Y$ as a subspace. The map $r:M_f\to Y$ given by $r[(x,s)]=f(x)$ and $r[y]=y$ satisfies
$r\circ i=f$ and $r\circ j=\mathrm{id}_Y$. There is a homotopy from $\mathrm{id}_{M_f}$ to
$j\circ r$ that fixes $j(Y)$ throughout.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, pp. 2–3 and proof of Corollary 0.21, p. 17. -/
theorem deformation_retracts_onto_target : IsEmbedding (target f) ∧
    (retract f).comp (source f) = f ∧ (retract f).comp (target f) = ContinuousMap.id Y ∧
    (ContinuousMap.id (MappingCylinder f)).HomotopicRel ((target f).comp (retract f))
      (Set.range (target f)) :=
  ⟨Function.LeftInverse.isEmbedding (retract_target f) (retract f).continuous (target f).continuous,
    rfl, rfl, ⟨deformation f⟩⟩

/-- **Homotopy type of the mapping cylinder.** For $f:X\to Y$ the retraction $M_f\to Y$ is a
homotopy equivalence, with the target inclusion as its homotopy inverse.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Chapter 0, pp. 2–3. -/
def homotopyEquiv : ContinuousMap.HomotopyEquiv (MappingCylinder f) Y where
  toFun := retract f
  invFun := target f
  left_inv := ⟨(deformation f).toHomotopy.symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

end MappingCylinder
