/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients
-- Reduce the existing first-vertex model to check its action on all simplex operators.
import all MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients
public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Analysis.Convex.StdSimplexHull
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Homology of a cover with permutation coefficients on the base -/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Convexity Opposite
open scoped Simplicial
open LocalCoefficientSystem.SingularChains (vertexValue)

universe u

namespace LocalCoefficientSystem.Cover

variable {E X : TopCat.{u}} (p : E ⟶ X) (hp : IsCoveringMap p) (A : AddCommGrpCat.{u})

private abbrev Δ (n : SimplexCategoryᵒᵖ) := StdSimplex ℝ (Fin (n.unop.len + 1))

private abbrev base (n : SimplexCategoryᵒᵖ) : Δ n := StdSimplex.single 0

private abbrev Sm (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) := (TopCat.toSSet.obj X).obj n

private abbrev simplex {X : TopCat.{u}} {n : SimplexCategoryᵒᵖ} (s : Sm X n) := X.toSSetObjEquiv n s

private instance lpc (n : SimplexCategoryᵒᵖ) : LocallyPathConnectedSpace (Δ n) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.unop.len + 1))).toHomeomorph
  have := (MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights
    (𝕜 := ℝ) (ι := Fin (n.unop.len + 1))).locallyPathConnectedSpace
  exact e.symm.locallyPathConnectedSpace

private abbrev fib (x : X) := p ⁻¹' {x}

private abbrev atBase {n} (s : Sm X n) := simplex s (base n)

private abbrev project {n} (s : Sm E n) : Sm X n := (TopCat.toSSet.map p).app n s

private def idx (n) (t : Sm E n) : Σ s : Sm X n, fib p (atBase s) := ⟨project p t, ⟨atBase t, rfl⟩⟩

include hp in
private lemma idx_bij (n) : Function.Bijective (idx p n) := by
  constructor
  · intro t t' h
    have hs : project p t = project p t' := congrArg Sigma.fst h
    have he : atBase t = atBase t' := congrArg (fun a : Σ s : Sm X n, fib p (atBase s) ↦ a.2.val) h
    apply (E.toSSetObjEquiv n).injective
    apply DFunLike.coe_injective
    exact hp.eq_of_comp_eq (simplex t).continuous (simplex t').continuous
      (congrArg (fun τ : Sm X n ↦ (simplex τ : Δ n → X)) hs) (base n) he
  · rintro ⟨s, e⟩
    obtain ⟨l, ⟨hle, hlp⟩, _⟩ := hp.existsUnique_continuousMap_lifts (simplex s) (base n) e.val e.2
    refine ⟨(E.toSSetObjEquiv n).symm l, ?_⟩
    have hs : project p ((E.toSSetObjEquiv n).symm l) = s :=
      (X.toSSetObjEquiv n).injective (DFunLike.coe_injective hlp)
    apply Sigma.ext hs
    exact (Subtype.heq_iff_coe_eq (fun z ↦ by
      change p z = atBase (project p ((E.toSSetObjEquiv n).symm l)) ↔ p z = atBase s
      rw [hs])).mpr hle

/-- **The permutation local system of a covering space.**

At a point of the base, take the direct sum of one copy of the abelian group $A$ for
each point of the covering fiber. Transport along a path permutes the summands by forward
monodromy. Infinite and empty fibers are allowed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, Example 3H.2, printed p. 329, for coset coefficients;
the description by fibers on arbitrary covers uses the bundle convention on pp. 330–331. -/
@[expose] public def permutationSystem : LocalCoefficientSystem.{u, u} X :=
  hp.monodromyFunctor ⋙ sigmaConst.obj A

private abbrev sheet {x : X} (e : fib p x) : A ⟶ (permutationSystem p hp A).obj ⟨x⟩ :=
  Sigma.ι (fun _ : fib p x ↦ A) e

set_option backward.isDefEq.respectTransparency false in
/-- **Transport of a coefficient on a single sheet.**

Transport sends a coefficient on a marked sheet to the same coefficient on the sheet
reached by lifting the path. It does not average over the fiber.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, derived from the permutation coefficients in Example 3H.2,
printed p. 329, and path transport on pp. 330–331. -/
public theorem ι_transport {x y : X} (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    Sigma.ι (fun _ : p ⁻¹' {x} ↦ A) e ≫ ((permutationSystem p hp A).transport γ).hom =
      Sigma.ι (fun _ : p ⁻¹' {y} ↦ A) (hp.monodromy γ e) := by
  exact (Sigma.ι_comp_map' (g := fun _ : fib p x ↦ A) (f := fun _ : fib p y ↦ A)
    (hp.monodromy γ) (fun _ ↦ 𝟙 A) e).trans (Category.id_comp _)

private abbrev upstairs := ((singularChainComplexFunctor AddCommGrpCat.{u}).obj A).obj E

private abbrev families (n) (s : Sm X n) := ∐ fun _ : fib p (atBase s) ↦ A

private def degreeIso (n : ℕ) : (upstairs (E := E) A).X n ≅
    (permutationSystem p hp A).singularChainComplex.X n := by
  let e := Equiv.ofBijective (idx p (op ⦋n⦌)) (idx_bij p hp _)
  exact (Sigma.reindex e (fun _ ↦ A)) ≪≫
    (sigmaSigmaIso (fun s : Sm X (op ⦋n⦌) ↦ ↥(fib p (atBase s)))
      (fun _ _ ↦ A)).symm

private abbrev gen (n : ℕ) (t : Sm E (op ⦋n⦌)) : A ⟶ (upstairs (E := E) A).X n :=
  (TopCat.toSSet.obj E).ιChainComplex t

/-- **A singular simplex with a marked first-vertex sheet.**

For a covering map and an abelian coefficient group, a singular simplex downstairs and
a lift of its first vertex specify a summand in the permutation local chain group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, Example 3H.2, printed p. 329, and the first-vertex chains
on p. 331; the summand description combines the two. -/
public def simplexSheet (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (e : p ⁻¹' {vertexValue X s 0}) : A ⟶ (permutationSystem p hp A).singularChainComplex.X n :=
  sheet p hp A e ≫ SingularChains.incl (permutationSystem p hp A) n s

set_option backward.isDefEq.respectTransparency false in
private lemma generator_degreeIso (n : ℕ) (t : Sm E (op ⦋n⦌)) :
    gen A n t ≫ (degreeIso p hp A n).hom = simplexSheet p hp A n (project p t) ⟨atBase t, rfl⟩ := by
  let e := Equiv.ofBijective (idx p (op ⦋n⦌)) (idx_bij p hp _)
  change Sigma.ι ((fun _ ↦ A) ∘ e) t ≫ (Sigma.reindex e (fun _ ↦ A)).hom ≫ _ = _
  rw [← Category.assoc, Sigma.ι_reindex_hom]
  change Sigma.ι _ (e t) ≫ Sigma.desc _ = _
  exact Sigma.ι_comp_desc _ _

private abbrev restrict {Y : TopCat.{u}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (s : Sm Y n) :=
  (TopCat.toSSet.obj Y).map f s

private abbrev move {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (s : Sm X n) :
    fib p (atBase s) → fib p (atBase (restrict f s)) :=
  hp.monodromy ((SingularChains.route (base n) (SingularChains.induced f (base m))).map (simplex s))

private lemma move_lift {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : Sm E n) :
    move p hp f (project p t) ⟨atBase t, rfl⟩ = ⟨atBase (restrict f t), rfl⟩ :=
  hp.monodromy_map ((SingularChains.route (base n) (SingularChains.induced f (base m))).map
    (simplex t))

set_option backward.isDefEq.respectTransparency false in
private lemma map_lift {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : Sm E n) :
    simplexSheet p hp A n.unop.len (project p t) ⟨atBase t, rfl⟩ ≫
        (SingularChains.simplicialChains (permutationSystem p hp A)).map f =
      simplexSheet p hp A m.unop.len (project p (restrict f t)) ⟨atBase (restrict f t), rfl⟩ := by
  change (Sigma.ι _ _ ≫ Sigma.ι (families p A n) _) ≫ Sigma.desc _ = _
  rw [Category.assoc, Sigma.ι_comp_desc]
  change Sigma.ι _ _ ≫ Sigma.map' _ _ ≫ _ = _
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp]
  change Sigma.ι (fun _ : fib p (atBase (restrict f (project p t))) ↦ A)
    (move p hp f (project p t) ⟨atBase t, rfl⟩) ≫ _ = _
  rw [move_lift]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def simplicialIso : TopCat.toSSet.obj E ⋙ sigmaConst.obj A ≅
    SingularChains.simplicialChains (permutationSystem p hp A) := by
  refine NatIso.ofComponents (fun n ↦ degreeIso p hp A n.unop.len) ?_
  intro n m f
  apply Sigma.hom_ext (f := fun _ : Sm E n ↦ A)
  intro t
  change Sigma.ι (fun _ : Sm E n ↦ A) t ≫ Sigma.map' (restrict f) (fun _ ↦ 𝟙 A) ≫
      (degreeIso p hp A m.unop.len).hom = gen A n.unop.len t ≫ (degreeIso p hp A n.unop.len).hom ≫
        (SingularChains.simplicialChains (permutationSystem p hp A)).map f
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ← Category.assoc (gen A n.unop.len t),
    generator_degreeIso]
  exact (generator_degreeIso p hp A m.unop.len (restrict f t)).trans (map_lift p hp A f t).symm

/-- **Singular chains of a covering space as permutation local chains.**

For any covering map and any abelian coefficient group, the ordinary singular chain complex
of the total space is isomorphic to the singular chain complex of the base with its fiber
permutation local system. Neither connectedness nor a finite number of sheets is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, Example 3H.2, printed p. 329, for the cover associated to
a subgroup, and pp. 330–331 for first-vertex chains. The arbitrary-cover version is derived here. -/
public def chainIso :
    ((singularChainComplexFunctor AddCommGrpCat.{u}).obj A).obj E ≅
      (permutationSystem p hp A).singularChainComplex :=
  (alternatingFaceMapComplex _).mapIso (simplicialIso p hp A)

/-- **Coset coordinates on a marked permutation fiber.**

For a path-connected covering space, mark a lift of a basepoint and let $H$ be the image
of its fundamental group. The fiber of the permutation local system there is the direct
sum of copies of $A$ over the left cosets of $H$ in the fundamental group of the base.
The subgroup need not be normal.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, Example 3H.2, printed p. 329, using the fiber–coset
bijection of §1.3, proof of Proposition 1.32, printed p. 61, for path-connected total
and base spaces. Here only the component of the marked basepoint matters; categorical loop
multiplication exchanges the printed right-coset notation with left cosets. -/
public def cosetFiberIso [PathConnectedSpace E] {x : X} (e : p ⁻¹' {x}) :
    (∐ fun _ : FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq p.hom e.2).range ↦ A) ≅
      (permutationSystem p hp A).obj ⟨x⟩ :=
  Sigma.reindex (hp.quotientRangeEquivFiber e) (fun _ ↦ A)

/-- **The sheet represented by a coset summand.**

For a cover with path-connected total space and a marked lift, the summand indexed by the
left coset of a loop maps to the sheet reached by lifting that loop from the marked point.
The coefficient itself is unchanged.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, proof of Proposition 1.32, printed p. 61, for right cosets in
traversal order with both spaces path-connected. The summand formula in categorical order on
the marked component is derived here for the coefficients of §3.H, Example 3H.2, p. 329. -/
public theorem ι_cosetFiberIso_hom [PathConnectedSpace E] {x : X} (e : p ⁻¹' {x})
    (k : FundamentalGroup X x) :
    Sigma.ι (fun _ : FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq p.hom e.2).range ↦ A)
        (QuotientGroup.mk k) ≫ (cosetFiberIso p hp A e).hom =
      Sigma.ι (fun _ : p ⁻¹' {x} ↦ A) (hp.monodromy k.asHom e) :=
  Sigma.ι_reindex_hom (hp.quotientRangeEquivFiber e) (fun _ ↦ A) (QuotientGroup.mk k)

/-- **Loop action in coset coordinates of a covering space.**

With a marked lift in a path-connected covering space, transport by a loop $g$ sends
the coefficient on $kH$ to the same coefficient on $(gk)H$. Here multiplication of loops
uses categorical composition: traverse $k$ first and then $g$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, coset module in Example 3H.2, printed p. 329; the
transport formula expresses that action in the stated convention. -/
public theorem cosetFiberIso_transport [PathConnectedSpace E] {x : X} (e : p ⁻¹' {x})
    (g k : FundamentalGroup X x) :
    Sigma.ι (fun _ : FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq p.hom e.2).range ↦ A)
        (QuotientGroup.mk k) ≫
      (cosetFiberIso p hp A e).hom ≫ ((permutationSystem p hp A).transport g.asHom).hom =
      Sigma.ι (fun _ : FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq p.hom e.2).range ↦ A)
          (QuotientGroup.mk (g * k)) ≫
          (cosetFiberIso p hp A e).hom := by
  rw [← Category.assoc, ι_cosetFiberIso_hom p hp A e k]
  erw [ι_transport p hp A g.asHom (hp.monodromy k.asHom e)]
  rw [ι_cosetFiberIso_hom p hp A e (g * k)]
  congr 1
  exact (congrArg (fun f : Equiv.Perm (fib p x) ↦ f e) ((hp.monodromyPerm x).map_mul g k)).symm

/-- **The covering-chain comparison on an upstairs simplex.**

The comparison sends the summand of a singular simplex upstairs to the summand of its
projection downstairs, marked by the actual first vertex of the upstairs simplex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, derived from Example 3H.2, printed p. 329, using the
first-vertex chain model on p. 331. -/
public theorem ι_chainIso_hom (n : ℕ) (t : (TopCat.toSSet.obj E) _⦋n⦌) :
    (TopCat.toSSet.obj E).ιChainComplex t ≫ (chainIso p hp A).hom.f n =
      simplexSheet p hp A n ((TopCat.toSSet.map p).app _ t) ⟨vertexValue E t 0, rfl⟩ :=
    generator_degreeIso ..

/-- **Homology of a cover from its permutation local system.**

Ordinary singular homology of a covering space with coefficients in an abelian group is
isomorphic, in each nonnegative degree, to the homology of the base with coefficients in
the corresponding direct sum over the covering fiber. For a connected universal cover of
a path-connected base the fiber labels are the regular fundamental-group set.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, Example 3H.2, printed p. 329, for universal and subgroup
covers. The first-vertex formulation for arbitrary covers is derived here. -/
public def homologyIso (n : ℕ) :
    (permutationSystem p hp A).singularChainComplex.homology n ≅
      ((singularHomologyFunctor AddCommGrpCat.{u} n).obj A).obj E :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (chainIso p hp A).symm

/-- **The augmentation from permutation local chains to ordinary chains.**

For a cover of a space, forgetting the sheet labels gives a chain map from its permutation
local chains to ordinary singular chains on the base. Under the covering-chain isomorphism
this is the map of ordinary chains induced by the covering projection.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, derived from the chain identification in Example 3H.2,
printed p. 329; the augmentation is induced by the covering projection. -/
public def augmentation : (permutationSystem p hp A).singularChainComplex ⟶
    ((singularChainComplexFunctor AddCommGrpCat.{u}).obj A).obj X :=
  (chainIso p hp A).inv ≫ ((singularChainComplexFunctor AddCommGrpCat.{u}).obj A).map p

private lemma simplexSheet_inv (n : ℕ) (t : Sm E (op ⦋n⦌)) :
    simplexSheet p hp A n (project p t) ⟨atBase t, rfl⟩ ≫ (chainIso p hp A).inv.f n =
      gen A n t := by
  exact (((HomologicalComplex.eval _ _ n).mapIso (chainIso p hp A)).comp_inv_eq).mpr
    (generator_degreeIso p hp A n t).symm

include hp in
private lemma allSheets (n : ℕ) (P : ∀ s : Sm X (op ⦋n⦌), fib p (atBase s) → Prop)
    (h : ∀ t : Sm E (op ⦋n⦌), P (project p t) ⟨atBase t, rfl⟩)
    (s : Sm X (op ⦋n⦌)) (e : fib p (atBase s)) : P s e := by
  suffices ∀ z : Σ s : Sm X (op ⦋n⦌), fib p (atBase s), P z.1 z.2 from this ⟨s, e⟩
  intro z
  obtain ⟨t, rfl⟩ := (idx_bij p hp _).surjective z
  exact h t

set_option backward.isDefEq.respectTransparency false in
/-- **Augmenting a marked singular simplex forgets its sheet.**

In the permutation local chain group of a covering, the augmentation sends the coefficient
on any one first-vertex sheet of a simplex to that coefficient on the simplex itself.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, derived from Example 3H.2, printed p. 329, and the
first-vertex convention on p. 331. -/
public theorem simplexSheet_augmentation (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (e : p ⁻¹' {vertexValue X s 0}) :
    simplexSheet p hp A n s e ≫ (augmentation p hp A).f n =
      (TopCat.toSSet.obj X).ιChainComplex s := by
  apply allSheets p hp n (fun σ j ↦ simplexSheet p hp A n σ j ≫ _ = gen A n σ) _ s e
  intro t
  let f := ((singularChainComplexFunctor AddCommGrpCat.{u}).obj A).map p
  change simplexSheet p hp A n _ _ ≫ (chainIso p hp A).inv.f n ≫ f.f n = _
  rw [← Category.assoc, simplexSheet_inv p hp A n t]
  exact SSet.ι_chainComplexMap_f ..

/-- **Changing the coefficients of permutation local chains.**

A homomorphism of abelian groups gives a map of permutation local chain complexes for a
fixed covering. The coefficient changes while the simplex and its sheet label stay fixed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, coefficient group in Example 3H.2, printed p. 329; the
chain map for a coefficient homomorphism is derived here. -/
public def mapCoefficients {A B : AddCommGrpCat.{u}} (a : A ⟶ B) :
    (permutationSystem p hp A).singularChainComplex ⟶
      (permutationSystem p hp B).singularChainComplex :=
  (chainIso p hp A).inv ≫ ((singularChainComplexFunctor AddCommGrpCat.{u}).map a).app E ≫
    (chainIso p hp B).hom

set_option backward.isDefEq.respectTransparency false in
/-- **Change of coefficients on a marked sheet.**

On a simplex marked by a lift of its first vertex, change of coefficients applies the given
abelian group homomorphism within that same marked summand.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, derived from the arbitrary abelian coefficients in
Example 3H.2, printed p. 329, and first-vertex chains on p. 331. -/
public theorem simplexSheet_mapCoefficients {A B : AddCommGrpCat.{u}} (a : A ⟶ B) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (e : p ⁻¹' {vertexValue X s 0}) :
    simplexSheet p hp A n s e ≫ (mapCoefficients p hp a).f n = a ≫ simplexSheet p hp B n s e := by
  apply allSheets p hp n (fun σ j ↦ simplexSheet p hp A n σ j ≫ _ = a ≫ simplexSheet p hp B n σ j)
    _ s e
  intro t
  let f := ((singularChainComplexFunctor AddCommGrpCat.{u}).map a).app E
  have hι : gen A n t ≫ f.f n = a ≫ gen B n t := Sigma.ι_map (fun _ : Sm E (op ⦋n⦌) ↦ a) t
  change simplexSheet p hp A n _ _ ≫ (chainIso p hp A).inv.f n ≫ f.f n ≫ _ = _
  rw [← Category.assoc, simplexSheet_inv p hp A n t, ← Category.assoc, hι, Category.assoc]
  exact congrArg (a ≫ ·) (generator_degreeIso p hp B n t)

/-- **The covering-chain comparison respects coefficient maps.**

Changing coefficients commutes with the isomorphism from ordinary singular chains upstairs
to the fiber permutation chains downstairs. Both sides use the given homomorphism of
abelian coefficient groups.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.H, Example 3H.2, printed p. 329, for the identification with
abelian coefficients; the commuting square for a coefficient homomorphism is derived here. -/
public theorem chainIso_naturality {A B : AddCommGrpCat.{u}} (a : A ⟶ B) :
    (chainIso p hp A).hom ≫ mapCoefficients p hp a =
      ((singularChainComplexFunctor AddCommGrpCat.{u}).map a).app E ≫
        (chainIso p hp B).hom := by
  simp [mapCoefficients]

end LocalCoefficientSystem.Cover
