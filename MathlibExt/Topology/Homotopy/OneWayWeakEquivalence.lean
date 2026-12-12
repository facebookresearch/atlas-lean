/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.AlgebraicTopology.SingularHomology.PathComponents
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-! # A weak equivalence which does not exist in reverse

Give the path components their original topologies but put them in a topological sum.
The resulting space remembers all paths, cubes and homotopies of cubes in the original.
It separates the labels, so a reverse weak equivalence can exist only if the labels
were already locally constant. This obstructs every reverse map, not only an inverse.
-/

public noncomputable section
open CategoryTheory Function Set Topology
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped unitInterval
namespace PathComponentSum

universe u v
variable (X : TopCat.{u})

/- The map from the topological sum is given by the original component inclusions. -/
def project : TopCat.of (Σ c, X.pathComponentSubspace c) ⟶ X :=
  TopCat.ofHom ⟨fun z ↦ X.pathComponentι z.1 z.2, continuous_sigma fun _ ↦ continuous_subtype_val⟩

private def points : (Σ c, X.pathComponentSubspace c) ≃ X :=
  Equiv.sigmaFiberEquiv (ZerothHomotopy.mk (X := X))

theorem bijective : Bijective (project X) := (points X).bijective

private def label : C((Σ c, X.pathComponentSubspace c), TopCat.discrete.obj (ZerothHomotopy X)) :=
  ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩

private theorem joined_iff (a b : Σ c, X.pathComponentSubspace c) : Joined a b ↔ a.1 = b.1 := by
  constructor
  · rintro ⟨p⟩
    have h := ((label X).continuous.comp p.continuous).isConst_of_preconnectedSpace (0 : I) 1
    change (label X) a = (label X) b
    simpa only [comp_apply, p.source, p.target] using h
  · obtain ⟨i, a⟩ := a; obtain ⟨j, b⟩ := b; rintro rfl
    exact (Joined.map (PathConnectedSpace.joined a b) continuous_sigmaMk)

theorem components_open (z : Σ c, X.pathComponentSubspace c) : IsOpen (pathComponent z) := by
  have e : pathComponent z = Sigma.fst ⁻¹' {z.1} := by
    ext w; exact (joined_iff X z w).trans eq_comm
  rw [e]; exact isOpen_sigma_fst_preimage _

variable {D : Type v} [TopologicalSpace D]

/-- **Lifting a map into the sum of path components is an openness test.**
A continuous map $f:D\to X$ lifts continuously to the topological sum of the path
components of $X$ exactly when the inverse image of each component is open in $D$.
The set-theoretic lift is unique since the projection is bijective.

Source: Derived here for the example posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 18, p. 359. -/
theorem lift_iff (f : C(D, X)) :
    (∃ g : C(D, Σ c, X.pathComponentSubspace c), ∀ d, project X (g d) = f d) ↔
      ∀ c : ZerothHomotopy X, IsOpen {d | ZerothHomotopy.mk (f d) = c} := by
  constructor
  · rintro ⟨g, hg⟩ c
    have e : {d | ZerothHomotopy.mk (f d) = c} = g ⁻¹' (Sigma.fst ⁻¹' {c}) := by
      ext d; change ZerothHomotopy.mk (f d) = c ↔ (g d).1 = c
      rw [← hg, show ZerothHomotopy.mk (project X (g d)) = (g d).1 from (g d).2.property]
    rw [e]; exact (isOpen_sigma_fst_preimage _).preimage g.continuous
  · intro ho
    let g := (points X).symm ∘ f
    refine ⟨⟨g, ?_⟩, fun _ ↦ rfl⟩
    apply continuous_iff_continuousAt.mpr; intro d
    let c := ZerothHomotopy.mk (f d)
    let s := {t | ZerothHomotopy.mk (f t) = c}
    have h : ContinuousOn g s := by
      rw [continuousOn_iff_continuous_domRestrict]
      let k : C(s, X.pathComponentSubspace c) := ⟨fun t ↦ ⟨f t, t.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have e : s.domRestrict g = Sigma.mk c ∘ k := by
        funext t; apply (points X).injective; rfl
      rw [e]; exact continuous_sigmaMk.comp k.continuous
    exact h.continuousAt ((ho c).mem_nhds rfl)

private def liftConnected [PathConnectedSpace D] (f : C(D, X)) :
    C(D, Σ c, X.pathComponentSubspace c) :=
  let d₀ := Classical.choice (inferInstance : Nonempty D)
  let k : C(D, X.pathComponentSubspace (.mk (f d₀))) := ⟨fun d ↦ ⟨f d,
    X.zerothHomotopy_mk_eq_of_pathConnectedSpace f d d₀⟩, f.continuous.subtype_mk _⟩
  ⟨Sigma.mk _ ∘ k, continuous_sigmaMk.comp k.continuous⟩

/- This proof only tests on path-connected domains: the interval, a cube, and its cylinder. -/
private theorem weak_of_lifts {A B : TopCat.{u}} (f : A ⟶ B) (hf : Bijective f)
    (hl : ∀ {K : Type} [TopologicalSpace K] [PathConnectedSpace K] (a : C(K, B)),
      ∃ b : C(K, A), ∀ t, f (b t) = a t) : IsWeakHomotopyEquivalence f := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  refine ⟨fun y ↦ ?_, fun a b ⟨p⟩ ↦ ?_, fun n _ x ↦ ⟨fun a ↦ ?_, fun a b h ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hf.surjective y; exact ⟨x, Joined.refl _⟩
  · obtain ⟨q, hq⟩ := hl p.toContinuousMap
    exact ⟨⟨q, hf.injective ((hq 0).trans p.source), hf.injective ((hq 1).trans p.target)⟩⟩
  · obtain ⟨b, hb⟩ := hl a.val
    let g : GenLoop (Fin n) A x := ⟨b, fun t ht ↦ hf.injective ((hb t).trans (a.property t ht))⟩
    exact ⟨g, congrArg Quotient.mk'' (GenLoop.ext _ _ hb)⟩
  · obtain ⟨H⟩ := (Quotient.exact h : GenLoop.Homotopic (mapLoop f n x a) (mapLoop f n x b))
    obtain ⟨G, hG⟩ := hl H.toContinuousMap
    apply Quotient.sound
    exact ⟨{ toContinuousMap := G
             map_zero_left := fun t ↦ hf.injective ((hG (0,t)).trans (H.apply_zero t))
             map_one_left := fun t ↦ hf.injective ((hG (1,t)).trans (H.apply_one t))
             prop' := fun s t ht ↦ hf.injective ((hG (s,t)).trans (H.prop' s t ht)) }⟩

/-- **The sum of the path components maps by a weak equivalence to the original space.**
For every space, even the empty space, the continuous bijection from the topological
sum of its path components onto the space induces a bijection of path components and
isomorphisms of all positive homotopy groups at every basepoint. No openness or local
path-connectedness of the components is assumed.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 18, p. 359; weak equivalences are defined on p. 352. -/
theorem weak_project : IsWeakHomotopyEquivalence (project X) :=
  weak_of_lifts _ (bijective X) fun a ↦ ⟨liftConnected X a, fun _ ↦ rfl⟩

private theorem open_of_reverse (g : X ⟶ TopCat.of (Σ c, X.pathComponentSubspace c))
    (hg : ∀ x y : X, Joined (g x) (g y) → Joined x y) (x : X) : IsOpen (pathComponent x) := by
  have e : pathComponent x = g ⁻¹' (Sigma.fst ⁻¹' {(g x).1}) := by
    ext y; change Joined x y ↔ (g y).1 = (g x).1
    exact ⟨fun h ↦ ((joined_iff X _ _).mp (h.map g.hom.continuous)).symm,
      fun h ↦ hg _ _ ((joined_iff X _ _).mpr h.symm)⟩
  rw [e]; exact (isOpen_sigma_fst_preimage _).preimage g.hom.continuous

/-- **The component-sum projection is a homeomorphism exactly for open components.**
The canonical projection is always a continuous bijection. It is an isomorphism of
topological spaces precisely when every path component of the original space is open.
This is weaker than asking every open subspace to have open path components.

Source: Derived here for the construction in the solution of the problem posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, Exercise 18, p. 359. -/
theorem isIso_iff : IsIso (project X) ↔ ∀ x : X, IsOpen (pathComponent x) := by
  constructor
  · intro h; apply open_of_reverse X (inv (project X)); intro a b hab
    simpa using hab.map (project X).hom.continuous
  · intro h; apply TopCat.isIso_of_bijective_of_isOpenMap _ (bijective X)
    apply isOpenMap_sigma.mpr; intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    change IsOpenMap ((↑) : {y : X // ZerothHomotopy.mk y = .mk x} → X)
    have ho : IsOpen (ZerothHomotopy.mk ⁻¹' {ZerothHomotopy.mk x}) :=
      ZerothHomotopy.preimage_singleton_eq_pathComponent x ▸ h x
    exact ho.isOpenMap_subtype_val

/-- **Existence of any reverse weak equivalence detects open path components.**
Let $S$ be the topological sum of the path components of $X$. There exists a weak
homotopy equivalence $X\to S$ if and only if every path component of $X$ is open.
The reverse map need not be specified in advance or assumed to invert the projection:
it need only reflect joinedness on points for the necessity argument.

Source: This criterion is derived here for the one-way example posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §4.1, Exercise 18, p. 359. -/
theorem reverse_iff : (∃ g : X ⟶ TopCat.of (Σ c, X.pathComponentSubspace c),
    IsWeakHomotopyEquivalence g) ↔ ∀ x : X, IsOpen (pathComponent x) := by
  constructor
  · rintro ⟨g, hg⟩; exact open_of_reverse X g hg.2.1
  · intro ho
    let := (isIso_iff X).mpr ho
    let e := TopCat.homeoOfIso (asIso (project X))
    exact ⟨TopCat.ofHom e.symm, weak_of_lifts _ e.symm.bijective fun a ↦
      ⟨(⟨e, e.continuous⟩ : C(_, _)).comp a, fun t ↦ e.symm_apply_apply (a t)⟩⟩

/-- **Maps from spaces with open path components lift uniquely.**
For any $D$ whose path components are open and any continuous $f:D\to X$, there is
exactly one continuous lift of $f$ to the component sum. In particular this applies
to every locally path-connected domain. Along with the open summands, this is the
universal property of the construction; it does not require $X$ to have open components.

Source: Derived here from the path-component construction for the problem posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, Exercise 18, p. 359. -/
theorem unique_lift (ho : ∀ d : D, IsOpen (pathComponent d)) (f : C(D, X)) :
    ∃! g : C(D, Σ c, X.pathComponentSubspace c), ∀ d, project X (g d) = f d := by
  have opn (c : ZerothHomotopy X) : IsOpen {d | ZerothHomotopy.mk (f d) = c} := by
    apply isOpen_iff_mem_nhds.mpr; intro d hd
    apply Filter.mem_of_superset ((ho d).mem_nhds (mem_pathComponent_self d))
    intro y (hy : Joined d y); exact (Quotient.sound (hy.map f.continuous).symm).trans hd
  obtain ⟨g, hg⟩ := (lift_iff X f).mpr opn
  exact ⟨g, hg, fun k hk ↦ ContinuousMap.ext fun d ↦ (bijective X).injective
    ((hk d).trans (hg d).symm)⟩

private lemma joined_discrete {T : Type*} (a b : TopCat.discrete.obj T) (h : Joined a b) :
    a = b := by
  obtain ⟨p⟩ := h; simpa only [p.source, p.target] using
    p.continuous.isConst_of_preconnectedSpace (0 : I) 1

/-- **The identity from the discrete topology is weak precisely for singleton path components.**
On any space $X$ the identity from the discrete copy to $X$ is a weak homotopy
equivalence if and only if no two distinct points are joined by a path in $X$.
In this case every continuous cube and every homotopy of cubes in $X$ is constant.
This criterion concerns paths, not connected components.

Source: Derived here for the example posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 18, p. 359. -/
theorem discrete_weak_iff : IsWeakHomotopyEquivalence (TopCat.adj₁.counit.app X) ↔
    ∀ x y : X, Joined x y → x = y := by
  constructor
  · intro h x y hxy; exact joined_discrete (T := (X : Type u)) x y (h.2.1 x y hxy)
  · intro h; apply weak_of_lifts _ (bijective_id : Bijective (id : X → X))
    intro K _ _ a
    let k := Classical.choice (inferInstance : Nonempty K)
    exact ⟨ContinuousMap.const _ (a k : TopCat.discrete.obj (X : Type u)),
      fun t ↦ h _ _ ((PathConnectedSpace.joined k t).map a.continuous)⟩

/-- **A weak equivalence back to the discrete copy forces discreteness.**
Suppose all path components of $X$ are singletons. A weak equivalence from $X$ to
the discrete space on its underlying set exists if and only if $X$ itself is discrete.
Necessity uses only that the map reflects joinedness, so an arbitrary reindexing of
points cannot avoid the obstruction.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 18, p. 359. -/
theorem discrete_reverse_iff (hp : ∀ x y : X, Joined x y → x = y) :
    (∃ g : X ⟶ TopCat.discrete.obj (X : Type u), IsWeakHomotopyEquivalence g) ↔
      DiscreteTopology X := by
  constructor
  · rintro ⟨g, hg⟩; apply discreteTopology_iff_isOpen_singleton.mpr; intro x
    have hinj : Injective g := fun a b e ↦ hp _ _ (hg.2.1 a b (e ▸ Joined.refl _))
    have e : g ⁻¹' {g x} = {x} := Set.ext fun _ ↦ hinj.eq_iff
    rw [← e]
    exact (isOpen_discrete _).preimage g.hom.continuous
  · intro h
    let g : X ⟶ TopCat.discrete.obj (X : Type u) :=
      TopCat.ofHom (X := X) (Y := TopCat.discrete.obj (X : Type u))
        ⟨id, continuous_of_discreteTopology⟩
    exact ⟨g, weak_of_lifts g bijective_id fun a ↦
      ⟨(TopCat.adj₁.counit.app X).hom.comp a, fun _ ↦ rfl⟩⟩

/-- **The discrete rationals map by a weak equivalence to the usual rationals, but not conversely.**
The identity from discrete $\mathbb Q$ to $\mathbb Q$ with its metric topology is a
weak homotopy equivalence. There is no weak homotopy equivalence whatsoever in the
reverse direction: rational paths are constant, yet no rational singleton is open.

Source: The request for an example is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 18, p. 359. The rational example and the criteria above are
derived here, not an answer stated in the book. -/
theorem rationals : IsWeakHomotopyEquivalence (TopCat.adj₁.counit.app (TopCat.of ℚ)) ∧
    ¬ ∃ g : TopCat.of ℚ ⟶ TopCat.discrete.obj ℚ, IsWeakHomotopyEquivalence g := by
  have hp (x y : ℚ) (h : Joined x y) : x = y := by
    obtain ⟨p⟩ := h; exact (isPreconnected_range p.continuous).subsingleton
      ⟨0, p.source⟩ ⟨1, p.target⟩
  refine ⟨(discrete_weak_iff _).mpr hp, fun e ↦ ?_⟩
  have hd := (discrete_reverse_iff (TopCat.of ℚ) hp).mp e
  exact not_isOpen_singleton (0 : ℚ) (discreteTopology_iff_isOpen_singleton.mp hd 0)

end PathComponentSum
