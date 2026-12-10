/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.PointedTopCat
public import MathlibExt.Topology.Compactness.WeakHausdorffSpace
public import MathlibExt.Topology.CWComplex.ProductTopology
import MathlibExt.Topology.Compactness.WeakHausdorffCollapse
import MathlibExt.Topology.Category.CompactlyGenerated.GeneratedBy

/-!
# Smash products of based compactly generated weak Hausdorff spaces

Collapse the coordinate wedge after taking the compactly generated product. Ordinary product
continuity alone would not establish the required quotient topology.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  149–208, §6.1, Definition 6.1.1 and the smash-product formula. Page numbers pp. 64–65 are
  those of the authors' arXiv version, math/9801077v2.
* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 10, and Appendix, Theorem A.6, p. 524. Page numbers here are those of that edition.
-/

public section

open CategoryTheory
open scoped Topology TopCat

universe u

namespace MathlibExt.Topology.SmashProductWanted

/-- Based compactly generated weak Hausdorff spaces. -/
abbrev BasedSpace :=
  { X : PointedTopCat.{u} //
    CompactlyGeneratedSpace X.right ∧ WeakHausdorffSpace X.right }

/-- **Coordinate wedge of based spaces.** For based compactly generated weak Hausdorff spaces
$(X,x_0)$ and $(Y,y_0)$, the coordinate wedge is the subset of $X\times Y$ consisting of the pairs
$(x,y)$ such that $y=y_0$ or $x=x_0$. -/
@[expose] def wedge (X Y : BasedSpace.{u}) : Set (X.val.right × Y.val.right) :=
  { p | p.2 = Y.val.hom PUnit.unit ∨ p.1 = X.val.hom PUnit.unit }

/-- A basepoint is a vertex when it lies in a zero-dimensional cell. -/
@[expose] def IsBasedAtVertex (X : PointedTopCat.{u}) (c : TopCat.CWComplex X.right) : Prop :=
  ∃ γ : c.Cells, γ.j = 0 ∧ ∃ t : 𝔻 γ.j, γ.ι t = X.hom PUnit.unit

/-- The CW product topology is the final topology for products of characteristic maps
of closed cells, each product of disks carrying its usual product topology. -/
@[expose, instance_reducible]
noncomputable def cwProductTopology (X Y : PointedTopCat.{u})
    (c : TopCat.CWComplex X.right) (d : TopCat.CWComplex Y.right) :
    TopologicalSpace (X.right × Y.right) :=
  ⨆ (γ : c.Cells) (δ : d.Cells),
    TopologicalSpace.coinduced
      (fun p : (𝔻 γ.j) × (𝔻 δ.j) => (γ.ι p.1, δ.ι p.2)) inferInstance

/-- For each pair of based compactly generated weak Hausdorff spaces $(X,x_0),(Y,y_0)$, the data
give a based compactly generated weak Hausdorff space $S(X,Y)$ and a surjection
$q:X\times Y\to S(X,Y)$. Write $W=X\times\{y_0\}\cup\{x_0\}\times Y$. Two pairs have the same image
exactly when they are equal or both lie in $W$. The basepoint fibre is $W$, and $S(X,Y)$ has the
quotient topology induced by $q$ from $k(X\times Y)$. For based continuous maps $f:X\to X'$ and
$g:Y\to Y'$, the data give a based continuous map taking $q(x,y)$ to $q'(f(x),g(y))$. For CW
structures on $X$ and $Y$ with both basepoints vertices, the topology of $k(X\times Y)$ is the final
topology for products of the two structures' closed-disk characteristic maps. -/
structure SmashProductData where
  /-- The pointed smash product of each pair of inputs. -/
  obj : BasedSpace.{u} → BasedSpace.{u} → PointedTopCat.{u}
  /-- The smash product is compactly generated. -/
  compactlyGenerated (X Y : BasedSpace.{u}) : CompactlyGeneratedSpace (obj X Y).right
  /-- The smash product is weak Hausdorff. -/
  weakHausdorff (X Y : BasedSpace.{u}) : WeakHausdorffSpace (obj X Y).right
  /-- The projection from the underlying product to the smash product. -/
  quotient (X Y : BasedSpace.{u}) : X.val.right × Y.val.right → (obj X Y).right
  /-- Every smash-product point is represented by a product point. -/
  surjective (X Y : BasedSpace.{u}) : Function.Surjective (quotient X Y)
  /-- Exactly the wedge is collapsed; all other equivalence classes are singletons. -/
  eq_iff (X Y : BasedSpace.{u}) (p p' : X.val.right × Y.val.right) :
    quotient X Y p = quotient X Y p' ↔
      p = p' ∨ (p ∈ wedge X Y ∧ p' ∈ wedge X Y)
  /-- The topology is the quotient of the compactly generated product topology. -/
  quotient_topology (X Y : BasedSpace.{u}) :
    (inferInstance : TopologicalSpace (obj X Y).right) =
      TopologicalSpace.coinduced (quotient X Y)
        (TopologicalSpace.compactlyGenerated.{u} (X.val.right × Y.val.right))
  /-- The collapsed wedge is precisely the basepoint's fiber. -/
  basepoint_iff (X Y : BasedSpace.{u}) (p : X.val.right × Y.val.right) :
    quotient X Y p = (obj X Y).hom PUnit.unit ↔ p ∈ wedge X Y
  /-- Two based continuous maps induce a based continuous map of smash products. -/
  map {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val) (g : Y.val ⟶ Y'.val) :
    obj X Y ⟶ obj X' Y'
  /-- The induced map acts on representatives by the coordinatewise product. -/
  map_quotient {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val)
      (g : Y.val ⟶ Y'.val) (p : X.val.right × Y.val.right) :
    (map f g).right (quotient X Y p) = quotient X' Y' (f.right p.1, g.right p.2)
  /-- For CW inputs based at vertices, the compactly generated product has its CW topology. -/
  cw_topology (X Y : BasedSpace.{u}) (c : TopCat.CWComplex X.val.right)
      (d : TopCat.CWComplex Y.val.right)
      (hX : IsBasedAtVertex X.val c) (hY : IsBasedAtVertex Y.val d) :
    TopologicalSpace.compactlyGenerated.{u} (X.val.right × Y.val.right) =
      cwProductTopology X.val Y.val c d


-- Work on a type synonym so the compactly generated topology and the ordinary product topology
-- never compete for a single typeclass instance.
private abbrev Probes := CompactlyGenerated.compactHausProbes.{u}
private abbrev KProd (X Y : BasedSpace.{u}) :=
  Topology.WithGeneratedByTopology Probes.{u} (X.val.right × Y.val.right)

private def coords (X Y : BasedSpace.{u}) : KProd X Y ≃ X.val.right × Y.val.right :=
  Topology.WithGeneratedByTopology.equiv

private instance kGenerated (X Y : BasedSpace.{u}) : CompactlyGeneratedSpace (KProd X Y) :=
  Topology.isGeneratedBy_compactHausProbes_iff.mp inferInstance

private instance kWeak (X Y : BasedSpace.{u}) : WeakHausdorffSpace (KProd X Y) := by
  let _ : CompactlyGeneratedSpace X.val.right := X.2.1
  let _ : CompactlyGeneratedSpace Y.val.right := Y.2.1
  apply uWeakHausdorffSpace_iff_isClosed_equalizer.mpr
  intro K f g
  let c : C(KProd X Y, X.val.right × Y.val.right) :=
    ⟨coords X Y, Topology.WithGeneratedByTopology.continuous_equiv⟩
  have hx := uWeakHausdorffSpace_iff_isClosed_equalizer.mp X.2.2 K
    (ContinuousMap.fst.comp (c.comp f)) (ContinuousMap.fst.comp (c.comp g))
  have hy := uWeakHausdorffSpace_iff_isClosed_equalizer.mp Y.2.2 K
    (ContinuousMap.snd.comp (c.comp f)) (ContinuousMap.snd.comp (c.comp g))
  convert hx.inter hy using 1
  ext k; exact (coords X Y).injective.eq_iff.symm.trans Prod.ext_iff

private theorem wedgeClosed (X Y : BasedSpace.{u}) : IsClosed (coords X Y ⁻¹' wedge X Y) := by
  let _ : WeakHausdorffSpace X.val.right := X.2.2
  let _ : WeakHausdorffSpace Y.val.right := Y.2.2
  let _ : T1Space X.val.right := UWeakHausdorffSpace.toT1Space.{u} _
  let _ : T1Space Y.val.right := UWeakHausdorffSpace.toT1Space.{u} _
  exact ((isClosed_singleton.preimage continuous_snd).union
    (isClosed_singleton.preimage continuous_fst)).preimage
      (Topology.WithGeneratedByTopology.continuous_equiv (X := Probes))

private def rel (X Y : BasedSpace.{u}) : Setoid (KProd X Y) where
  r a b := a = b ∨ coords X Y a ∈ wedge X Y ∧ coords X Y b ∈ wedge X Y
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun p ↦ Or.inr p.symm),
    fun h k ↦ by
      rcases h with rfl | ⟨ha, hb⟩
      · exact k
      · rcases k with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩⟩

private abbrev Q (X Y : BasedSpace.{u}) := Quotient (rel X Y)
private def proj (X Y : BasedSpace.{u}) (p : X.val.right × Y.val.right) : Q X Y :=
  Quotient.mk _ ((coords X Y).symm p)
private def base (X Y : BasedSpace.{u}) :=
  (X.val.hom PUnit.unit, Y.val.hom PUnit.unit)
private def obj' (X Y : BasedSpace.{u}) : PointedTopCat.{u} :=
  Under.mk (TopCat.const (X := TopCat.of PUnit) (Y := TopCat.of (Q X Y)) (proj X Y (base X Y)))

private theorem mapWedge {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val) (g : Y.val ⟶ Y'.val)
    {p : X.val.right × Y.val.right} (hp : p ∈ wedge X Y) :
    (f.right p.1, g.right p.2) ∈ wedge X' Y' := by
  rcases hp with h | h
  · exact Or.inl (by change g.right p.2 = _; rw [h, PointedTopCat.map_basepoint])
  · exact Or.inr (by change f.right p.1 = _; rw [h, PointedTopCat.map_basepoint])

private def kmap {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val) (g : Y.val ⟶ Y'.val) :
    C(KProd X Y, KProd X' Y') :=
  ⟨(coords X' Y').symm ∘ Prod.map f.right g.right ∘ (coords X Y),
    (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff Probes _).mpr
      ((f.right.hom.continuous.prodMap g.right.hom.continuous).comp
        Topology.WithGeneratedByTopology.continuous_equiv)⟩

private def smashMap {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val) (g : Y.val ⟶ Y'.val) :
    C(Q X Y, Q X' Y') := by
  have h {a b : KProd X Y} (hab : (rel X Y).r a b) :
      (rel X' Y').r (kmap f g a) (kmap f g b) :=
    hab.elim (fun e ↦ Or.inl (congrArg _ e)) (fun w ↦ Or.inr ⟨mapWedge f g w.1, mapWedge f g w.2⟩)
  exact ⟨Quotient.map (kmap f g) (fun _ _ ↦ h),
    (kmap f g).continuous.quotient_map' (fun _ _ ↦ h)⟩

private def pointedMap {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val) (g : Y.val ⟶ Y'.val) :
    obj' X Y ⟶ obj' X' Y' := Under.homMk (TopCat.ofHom (smashMap f g)) (by
      apply TopCat.ext; intro p
      apply Quotient.sound; right
      exact ⟨mapWedge f g (p := base X Y) (Or.inl rfl), Or.inl rfl⟩)

/-- **Smash product of based compactly generated weak Hausdorff spaces.** For two such spaces
$(X,x_0)$ and $(Y,y_0)$, collapse $X\times\{y_0\}\cup\{x_0\}\times Y$ in the compactly
generated product $k(X\times Y)$. The resulting based quotient is compactly generated and weak
Hausdorff, with the image of the collapsed subspace as basepoint. Pairs of based continuous
maps act on representatives coordinatewise. For CW structures with the basepoints at vertices,
the topology on $k(X\times Y)$ is the final topology for products of characteristic disks.

Source: M. Hovey, B. Shipley and J. Smith,
[*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), J. Amer. Math. Soc. 13
(2000), §6.1, Definition 6.1.1 and the smash-product formula; pp. 64–65 in the authors'
[arXiv version](https://arxiv.org/abs/math/9801077v2).

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Smash Product”, p. 10, and Appendix, Theorem A.6, p. 524. -/
noncomputable def smashProduct : SmashProductData.{u} where
  obj := obj'
  quotient := proj
  compactlyGenerated X Y := inferInstanceAs (CompactlyGeneratedSpace (Q X Y))
  weakHausdorff X Y := Topology.IsQuotientMap.weakHausdorffSpace_of_collapse
    (isQuotientMap_quotient_mk' (s := rel X Y)) (wedgeClosed X Y) (fun _ _ ↦ Quotient.eq)
  surjective X Y := Quotient.mk_surjective
  eq_iff X Y _ _ := Quotient.eq
  quotient_topology X Y := by
    exact congrArg (TopologicalSpace.coinduced (proj X Y))
      (TopologicalSpace.generatedBy_compactHausProbes_eq_compactlyGenerated.{u}
        (Y := X.val.right × Y.val.right))
  basepoint_iff X Y p := by
    change proj X Y p = proj X Y (base X Y) ↔ _
    rw [show proj X Y p = proj X Y (base X Y) ↔ p = base X Y ∨
      p ∈ wedge X Y ∧ base X Y ∈ wedge X Y from Quotient.eq]
    exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ Or.inl rfl) And.left, fun h ↦ Or.inr ⟨h, Or.inl rfl⟩⟩
  map := pointedMap
  map_quotient _ _ _ := rfl
  cw_topology _ _ c d _ _ := TopCat.CWComplex.compactlyGenerated_prod_eq c d

end MathlibExt.Topology.SmashProductWanted
