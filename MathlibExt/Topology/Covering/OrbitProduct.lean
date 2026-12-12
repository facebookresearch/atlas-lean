/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Algebra.Group.Action.Pi
import MathlibExt.Topology.Covering.Lemmas

/-! # Products of orbit coverings

For groups acting separately on spaces, taking orbits commutes with arbitrary products with
the product topology. In contrast, a product of quotient coverings with nonempty total space
is a covering only when the groups in all but finitely many coordinates are trivial.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Exercise 22, printed p. 81 (two factors).
-/

noncomputable section

namespace OrbitProduct

open Set Function Topology Filter
open scoped Topology

private def descend {G E X : Type*} [Group G] [MulAction G E] [TopologicalSpace E]
    [TopologicalSpace X] (p : E → X) (hp : IsQuotientMap p)
    (h : ∀ a b : E, p a = p b ↔ a ∈ MulAction.orbit G b) :
    Quotient (MulAction.orbitRel G E) ≃ₜ X := by
  let f : Quotient (MulAction.orbitRel G E) → X := Quotient.lift p fun a b hab ↦ (h a b).mpr hab
  have hf : IsQuotientMap f := (isQuotientMap_quotient_mk'.of_comp_iff (g := f)).mp hp
  refine (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hf, ?_⟩).homeomorph f
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact fun hh ↦ Quotient.sound ((h ..).mp hh)

section Binary

variable {G H E F X Y : Type*} [Group G] [Group H] [MulAction G E] [MulAction H F]

variable (G H E F) in
/-- **The separate action of two groups on a product of spaces.**

If $G$ acts on $E$ and $H$ on $F$, the pair $(g,h)$ sends $(x,y)$ to $(gx,hy)$. It is the
full product group that acts, rather than a single group acting diagonally.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for covering space actions. The action formula itself needs
no topological hypotheses. -/
public abbrev pairedAction : MulAction (G × H) (E × F) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul _ := Prod.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Prod.ext (mul_smul ..) (mul_smul ..)

private lemma pair_orbit {p : E → X} {q : F → Y}
    (hp : ∀ x y, p x = p y ↔ x ∈ MulAction.orbit G y)
    (hq : ∀ x y, q x = q y ↔ x ∈ MulAction.orbit H y) (x y : E × F) :
    letI := pairedAction G H E F
    Prod.map p q x = Prod.map p q y ↔ x ∈ MulAction.orbit (G × H) y := by
  let := pairedAction G H E F
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (hp ..).mp (congrArg Prod.fst h)
    obtain ⟨k, hk⟩ := (hq ..).mp (congrArg Prod.snd h)
    exact ⟨(g, k), Prod.ext hg hk⟩
  · rintro ⟨g, rfl⟩
    exact Prod.ext ((hp ..).mpr ⟨g.1, rfl⟩) ((hq ..).mpr ⟨g.2, rfl⟩)

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace Y]

/-- **Two quotient coverings give a quotient covering by the product group.**

Suppose $E\to X$ and $F\to Y$ are covering projections given by actions of $G$ and $H$,
respectively. The product projection $E\times F\to X\times Y$ is a covering projection
for the coordinatewise action of $G\times H$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81. -/
public theorem prodMap {p : E → X} {q : F → Y} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) :
    letI := pairedAction G H E F
    IsQuotientCoveringMap (Prod.map p q) (G × H) := by
  let := pairedAction G H E F
  have := hp.isCancelSMul
  have := hq.isCancelSMul
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨hp.isCoveringMap.prodMap hq.isCoveringMap, hp.surjective.prodMap hq.surjective,
    ⟨fun g ↦ ((hp.continuous_const_smul g.1).comp continuous_fst).prodMk
      ((hq.continuous_const_smul g.2).comp continuous_snd)⟩, ⟨?_⟩, ?_⟩
  · intro a b x h
    exact Prod.ext (IsCancelSMul.right_cancel a.1 b.1 x.1 (congrArg Prod.fst h))
      (IsCancelSMul.right_cancel a.2 b.2 x.2 (congrArg Prod.snd h))
  · exact pair_orbit (fun _ _ ↦ hp.apply_eq_iff_mem_orbit) (fun _ _ ↦ hq.apply_eq_iff_mem_orbit) _ _

variable (G H E F) in
/-- **The orbit space of a product action is the product of the orbit spaces.**

Let $G$ act on $E$ and $H$ on $F$, with each group element acting by a continuous map.
The quotient of $E\times F$ by the separate action of $G\times H$ is homeomorphic to
$(E/G)\times(F/H)$, with the quotient and product topologies.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for covering space actions. The general action statement
is derived here. -/
public def prodHomeomorph [ContinuousConstSMul G E] [ContinuousConstSMul H F] :
    letI := pairedAction G H E F
    Quotient (MulAction.orbitRel (G × H) (E × F)) ≃ₜ
      Quotient (MulAction.orbitRel G E) × Quotient (MulAction.orbitRel H F) := by
  letI := pairedAction G H E F
  exact descend
    (Prod.map (Quotient.mk (MulAction.orbitRel G E)) (Quotient.mk (MulAction.orbitRel H F)))
    (MulAction.isOpenQuotientMap_quotientMk.prodMap
      MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
    (pair_orbit (fun _ _ ↦ Quotient.eq) (fun _ _ ↦ Quotient.eq))

/-- **Product orbit coordinates on representatives.**

For the separate continuous actions of $G$ on $E$ and $H$ on $F$, the quotient homeomorphism
sends the orbit of $(x,y)$ to the pair of orbits of $x$ and $y$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for covering space actions. The representative formula for
general actions by homeomorphisms is derived here. -/
public theorem prodHomeomorph_mk [ContinuousConstSMul G E] [ContinuousConstSMul H F] (x : E × F) :
    letI := pairedAction G H E F
    prodHomeomorph G H E F (Quotient.mk _ x) =
      (Quotient.mk (MulAction.orbitRel G E) x.1, Quotient.mk (MulAction.orbitRel H F) x.2) := by
  exact Eq.refl _

end Binary

section Pi

variable {ι : Type*} {E X G : ι → Type*} [∀ i, Group (G i)] [∀ i, MulAction (G i) (E i)]
  {p : ∀ i, E i → X i}

private lemma pi_orbit (h : ∀ i, ∀ a b, p i a = p i b ↔ a ∈ MulAction.orbit (G i) b)
    (a b : ∀ i, E i) : Pi.map p a = Pi.map p b ↔ a ∈ MulAction.orbit (∀ i, G i) b := by
  constructor
  · intro hh
    choose g hg using fun i ↦ (h i (a i) (b i)).mp (congrFun hh i)
    exact ⟨g, funext hg⟩
  · rintro ⟨g, rfl⟩; exact funext fun i ↦ (h i ..).mpr ⟨g i, rfl⟩

variable [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (X i)]

/-- **Orbit quotients commute with arbitrary coordinatewise products.**

Give each space $E_i$ an action of a group $G_i$ by homeomorphisms. Then the orbit quotient of
the product by the full product group is homeomorphic to the product of the orbit quotients.
There is no finiteness condition on the index set or on the individual orbits.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for the binary product of covering space actions. The arbitrary
product of actions by homeomorphisms is derived here. -/
public def piHomeomorph (G E : ι → Type*) [∀ i, Group (G i)] [∀ i, MulAction (G i) (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, ContinuousConstSMul (G i) (E i)] :
    Quotient (MulAction.orbitRel (∀ i, G i) (∀ i, E i)) ≃ₜ
      ∀ i, Quotient (MulAction.orbitRel (G i) (E i)) :=
  descend (Pi.map fun i ↦ Quotient.mk (MulAction.orbitRel (G i) (E i)))
    (IsOpenQuotientMap.piMap fun _ ↦ MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
    (pi_orbit fun _ _ _ ↦ Quotient.eq)

/-- **The coordinates of an orbit in a product of group actions.**

For actions of the groups $G_i$ on the spaces $E_i$ by homeomorphisms, the orbit of a point
$(x_i)$ under the full product group has orbit coordinate $[x_i]$ at each index $i$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for two covering space actions. The arbitrary-index
representative formula is derived here. -/
public theorem piHomeomorph_mk [∀ i, ContinuousConstSMul (G i) (E i)] (x : ∀ i, E i) :
    piHomeomorph G E (Quotient.mk _ x) =
      fun i ↦ Quotient.mk (MulAction.orbitRel (G i) (E i)) (x i) := by
  exact Eq.refl _

variable (hp : ∀ i, IsQuotientCoveringMap (p i) (G i))

include hp in
private lemma sufficient (hs : (∀ i, E i) → {i | Nontrivial (G i)}.Finite) :
    IsQuotientCoveringMap (Pi.map p) (∀ i, G i) where
  __ := (IsOpenQuotientMap.piMap fun i ↦ (hp i).isOpenQuotientMap).isQuotientMap
  continuous_const_smul g := continuous_pi fun i ↦
    ((hp i).continuous_const_smul (g i)).comp (continuous_apply i)
  apply_eq_iff_mem_orbit := pi_orbit (fun i _ _ ↦ (hp i).apply_eq_iff_mem_orbit) _ _
  disjoint x := by
    classical
    choose U hU hsep using fun i ↦ (hp i).disjoint (x i)
    let S := {i | Nontrivial (G i)}
    refine ⟨S.pi U, set_pi_mem_nhds (hs x) (fun i _ ↦ hU i), ?_⟩
    rintro g ⟨_, ⟨v, hv, rfl⟩, hgv⟩
    ext i
    by_cases hi : i ∈ S
    · exact hsep i (g i) ⟨g i • v i, ⟨v i, hv i hi, rfl⟩, hgv i hi⟩
    · have : Subsingleton (G i) := not_nontrivial_iff_subsingleton.mp hi
      exact Subsingleton.elim _ _

include hp in
private lemma necessary (x : ∀ i, E i) (hc : IsCoveringMap (Pi.map p)) :
    {i | Nontrivial (G i)}.Finite := by
  classical
  obtain ⟨e, hx, he⟩ := hc.isLocalHomeomorph x
  have hb := e.open_source.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at hb
  obtain ⟨S, hS, V, hV, hsub⟩ := hb
  refine hS.subset ?_
  intro i hi
  by_contra hnot
  obtain ⟨g, hg⟩ := @exists_ne _ hi (1 : G i)
  let y := Function.update x i (g • x i)
  have hy : y ∈ e.source := hsub fun j hj ↦ by
    have hji : j ≠ i := fun eq ↦ hnot (eq ▸ hj)
    simpa [y, Function.update_of_ne hji] using mem_of_mem_nhds (hV j)
  have hpy : Pi.map p y = Pi.map p x := by
    ext j
    by_cases hji : j = i
    · subst j; simpa [Pi.map, y] using (hp i).map_smul g (e := x i)
    · simp [Pi.map, y, hji]
  have eq := e.injOn hy hx (show e y = e x by rw [← he]; exact hpy)
  have hyi : g • x i = x i := by simpa [y] using congrFun eq i
  have := (hp i).isCancelSMul
  exact hg (IsCancelSMul.right_cancel g 1 (x i) (hyi.trans (one_smul _ _).symm))

include hp in
/-- **When a product of quotient coverings is an ordinary covering.**

For a family of covering projections given by groups $G_i$ acting on $E_i$, the product
projection is a covering map exactly when its total space is empty or only finitely many of
the groups are nontrivial. This necessity holds even if the product is considered merely as
a map of spaces, with no group specified for the putative covering.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for two covering actions. The arbitrary-product criterion and
its empty-space exception are derived here. -/
public theorem isCoveringMap_pi_iff : IsCoveringMap (Pi.map p) ↔
    IsEmpty (∀ i, E i) ∨ {i | Nontrivial (G i)}.Finite := by
  constructor
  · intro hc
    exact (isEmpty_or_nonempty (∀ i, E i)).imp_right fun ⟨x⟩ ↦ necessary hp x hc
  · rintro (h | hs)
    · exact (sufficient hp fun x ↦ isEmptyElim x).isCoveringMap
    · exact (sufficient hp fun _ ↦ hs).isCoveringMap

include hp in
/-- **When the full product group acts as a covering group.**

If each $G_i$ acts as the covering group of a quotient projection $E_i\to X_i$, then their
product acts as a covering group of the product projection if and only if the product of the
$E_i$ is empty or all but finitely many $G_i$ are trivial. The orders of the finitely many
nontrivial groups can be infinite.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 22, printed p. 81, for the binary case. This precise infinite-product criterion
is derived here. -/
public theorem isQuotientCoveringMap_pi_iff : IsQuotientCoveringMap (Pi.map p) (∀ i, G i) ↔
    IsEmpty (∀ i, E i) ∨ {i | Nontrivial (G i)}.Finite := by
  refine ⟨fun h ↦ (isCoveringMap_pi_iff hp).mp h.isCoveringMap, ?_⟩
  rintro (h | hs)
  · exact sufficient hp fun x ↦ isEmptyElim x
  · exact sufficient hp fun _ ↦ hs

end Pi

end OrbitProduct
