/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Path

/-!
# The compact-open exponential law with a Hausdorff parameter

The compact-open spaces of maps out of a product and of families of maps are related by
ordinary currying. Only the inner variable needs to be locally compact for the exponential
homeomorphism: compact tests in the parameter can be treated separately. Without local
compactness, currying still embeds for Hausdorff factors; surjectivity is not asserted.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  Proposition A.16, pp. 531–532. Page numbers here are those of that edition.
-/

public section

open Set Topology Filter ContinuousMap
open scoped Topology

namespace ContinuousMap

variable {P X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]

-- The compact restrictions determine continuity into a compact-open space.
private theorem continuous_of_restrictions (f : P → C(X, Y))
    (h : ∀ K : Set X, IsCompact K → Continuous (fun p ↦ (f p).restrict K)) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro p
  exact (tendsto_compactOpen_iff_forall f (f p)).mpr (fun K hK ↦ (h K hK).continuousAt)

-- Test both variables on compact subspaces, where the local evaluation laws apply.
private theorem curry_cont [T2Space X] [T2Space Y] :
    Continuous (curry : C(X × Y, Z) → C(X, C(Y, Z))) := by
  apply continuous_of_restrictions; intro K hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply continuous_of_continuous_uncurry
  apply continuous_of_restrictions; intro L hL
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let inc : C(K × L, X × Y) := (subtypeVal K).prodMap (subtypeVal L)
  have hc : Continuous (fun f : C(X × Y, Z) ↦ (f.comp inc).curry) :=
    continuous_curry.comp (continuous_precomp inc)
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

-- On a compact test set in the product, use the two compact projections. This works for
-- a family with a known jointly continuous uncurried map, even if not all families have one.
private theorem continuous_of_curried [T2Space X] [T2Space Y] (f : P → C(X × Y, Z))
    (h : Continuous (fun p ↦ (f p).curry)) : Continuous f := by
  apply continuous_of_restrictions; intro S hS
  let K := Prod.fst '' S
  let L := Prod.snd '' S
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hS.image continuous_fst)
  let : CompactSpace L := isCompact_iff_compactSpace.mp (hS.image continuous_snd)
  let diag : C(S, K × L) := ⟨fun s ↦ (⟨s.val.1, mem_image_of_mem _ s.2⟩,
    ⟨s.val.2, mem_image_of_mem _ s.2⟩),
    (continuous_fst.comp continuous_subtype_val |>.subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val |>.subtype_mk _)⟩
  let r : C(C(Y, Z), C(L, Z)) := ⟨fun g ↦ g.restrict L, continuous_restrict L⟩
  have hk : Continuous (fun p ↦ r.comp (((f p).curry).restrict K)) :=
    (continuous_postcomp r).comp ((continuous_restrict K).comp h)
  exact (continuous_precomp diag).comp (continuous_uncurry.comp hk)

/-- **Currying embeds compact-open mapping spaces for Hausdorff factors.** If $X$ and $Y$
are Hausdorff and $Z$ is any space, sending $f:X\times Y\to Z$ to the family
$x\mapsto(y\mapsto f(x,y))$ is a topological embedding for the ordinary compact-open
topologies. Neither factor is required to be locally compact.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, proof of Proposition A.16, pp. 531–532, for the compact tests in
both factors. The embedding without a local compactness assumption is deduced here. -/
theorem isEmbedding_curry_of_t2Space [T2Space X] [T2Space Y] :
    IsEmbedding (curry : C(X × Y, Z) → C(X, C(Y, Z))) := by
  let e := (curry : C(X × Y, Z) → C(X, C(Y, Z)))
  have hi : Function.Injective e := fun _ _ he ↦ ContinuousMap.ext fun z ↦
    congrArg (fun g : C(X, C(Y, Z)) ↦ g z.1 z.2) he
  let k : range e → C(X × Y, Z) := fun F ↦ F.2.choose
  have hk (F : range e) : e (k F) = F.val := F.2.choose_spec
  have hc : Continuous k := continuous_of_curried k
    (continuous_subtype_val.congr (fun F ↦ (hk F).symm))
  let homeo : C(X × Y, Z) ≃ₜ range e :=
    ⟨Equiv.ofInjective e hi, (curry_cont (Z := Z)).subtype_mk _, by
      convert hc using 1; funext F; apply hi
      exact ((Equiv.ofInjective e hi).apply_symm_apply F |> congrArg Subtype.val).trans (hk F).symm⟩
  exact IsEmbedding.subtypeVal.comp homeo.isEmbedding

theorem mem_range_curry_iff (F : C(X, C(Y, Z))) :
    F ∈ range (curry : C(X × Y, Z) → C(X, C(Y, Z))) ↔
      Continuous (fun p : X × Y ↦ F p.1 p.2) := by
  constructor
  · rintro ⟨f, rfl⟩; exact f.continuous
  · intro h; exact ⟨⟨_, h⟩, rfl⟩

end ContinuousMap

namespace Homeomorph

variable (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Exponential law for the ordinary compact-open topology.** If $X$ is Hausdorff and $Y$
is locally compact Hausdorff, currying gives a homeomorphism from the space of continuous
maps $X\times Y\to Z$ to the space of continuous maps $X\to C(Y,Z)$, where all mapping
spaces have their compact-open topologies. Its inverse evaluates the given family at the
second coordinate. No local compactness of $X$ or separation axiom on $Z$ is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.16, pp. 531–532, with the parameter written first. -/
@[expose] def curryOfT2Space [T2Space X] [T2Space Y] [LocallyCompactSpace Y] :
    C(X × Y, Z) ≃ₜ C(X, C(Y, Z)) where
  toFun := ContinuousMap.curry
  invFun := ContinuousMap.uncurry
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isEmbedding_curry_of_t2Space.continuous
  continuous_invFun := (isEmbedding_curry_of_t2Space (X := X) (Y := Y) (Z := Z)).continuous_iff.mpr
    continuous_id

@[simp] theorem curryOfT2Space_apply [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X × Y, Z)) (x : X) (y : Y) : curryOfT2Space X Y Z f x y = f (x, y) := rfl

@[simp] theorem curryOfT2Space_symm_apply [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    (F : C(X, C(Y, Z))) (x : X) (y : Y) : (curryOfT2Space X Y Z).symm F (x, y) = F x y := rfl

end Homeomorph

namespace Path

open scoped unitInterval

variable (X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

/-- **Continuous families of paths with prescribed endpoints.** Let $X$ be Hausdorff and
$a,b$ points of a space $Y$. In the ordinary compact-open topology, the space of maps from
$X$ to the paths from $a$ to $b$ is homeomorphic to the subspace of continuous maps
$H:X\times [0,1]\to Y$ with $H(x,0)=a$ and $H(x,1)=b$ for every $x$. The homeomorphism
sends a family of paths to its evaluation on the cylinder.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.16, pp. 531–532, for the unrestricted exponential
law. The endpoint subspaces are matched here. -/
def familyHomeomorph (a b : Y) : C(X, Path a b) ≃ₜ
    {H : C(X × I, Y) // ∀ x, H (x, 0) = a ∧ H (x, 1) = b} := by
  let forget : C(Path a b, C(I, Y)) := ⟨Path.toContinuousMap, continuous_induced_dom⟩
  have emb : IsInducing forget := ⟨rfl⟩
  let e := Homeomorph.curryOfT2Space X I Y
  let forward (F : C(X, Path a b)) := e.symm (forget.comp F)
  let back (H : {H : C(X × I, Y) // ∀ x, H (x, 0) = a ∧ H (x, 1) = b}) : C(X, Path a b) :=
    ⟨fun x ↦ ⟨H.val.curry x, (H.2 x).1, (H.2 x).2⟩,
      continuous_induced_rng.mpr H.val.curry.continuous⟩
  refine { toFun := fun F ↦ ⟨forward F, fun x ↦ ⟨(F x).source, (F x).target⟩⟩
           invFun := back
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl
           continuous_toFun := (e.symm.continuous.comp (continuous_postcomp forget)).subtype_mk _
           continuous_invFun := (isInducing_postcomp (X := X) forget emb).continuous_iff.mpr
             (e.continuous.comp continuous_subtype_val) }

@[simp] theorem familyHomeomorph_apply {a b : Y} (F : C(X, Path a b)) (x : X) (t : I) :
    (familyHomeomorph X a b F).val (x, t) = F x t := by unfold familyHomeomorph; rfl

@[simp] theorem familyHomeomorph_symm_apply {a b : Y}
    (H : {H : C(X × I, Y) // ∀ x, H (x, 0) = a ∧ H (x, 1) = b}) (x : X) (t : I) :
    (familyHomeomorph X a b).symm H x t = H.val (x, t) := by unfold familyHomeomorph; rfl

end Path
