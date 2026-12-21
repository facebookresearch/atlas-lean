/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Diagonal quotients associated to a discrete principal covering

A group acts on the left on a principal covering and on its proposed fiber. In the
associated space both coordinates transform by the same element. No freeness is required
of the action on the fiber, and no finiteness is required of the group.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.G, pp. 322–323, and §4.G, p. 458.
-/

public noncomputable section
open Function Set Topology Filter
namespace AssociatedCover

variable (G E F : Type*) [Group G] [MulAction G E] [MulAction G F]

/-- **The diagonal orbit space of an action and a principal cover.** For left $G$-spaces
$E$ and $F$, identify $(e,y)$ with $(ge,gy)$ in $E\times F$ and use the quotient topology.
When $E$ is contractible and carries a covering-space action, the result is a model of the
Borel construction for $F$. Both actions are left actions; the second coordinate is not inverted.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, pp. 322–323 and §4.G, p. 458. The same diagonal quotient
for a possibly noncontractible principal cover is used here. -/
abbrev Total := MulAction.orbitRel.Quotient G (E × F)

variable {E F} in
@[expose] def point (e : E) (y : F) : Total G E F := Quotient.mk _ (e, y)

variable {G E F} {B : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
variable [ContinuousConstSMul G F] {p : E → B} (hp : IsQuotientCoveringMap p G)

omit [TopologicalSpace E] [TopologicalSpace F] [ContinuousConstSMul G F] in
theorem point_eq_iff {e d : E} {y z : F} : point G e y = point G d z ↔
    ∃ g : G, g • d = e ∧ g • z = y := by
  rw [point, point, Quotient.eq]; constructor
  · rintro ⟨g, h⟩; exact ⟨g, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨g, h, k⟩; exact ⟨g, Prod.ext h k⟩

include hp in
/-- **The diagonal action is a covering action.** Suppose $p:E\to B$ is a quotient
covering for a group $G$. Let $G$ act on $F$ by homeomorphisms. Then the diagonal
quotient map $E\times F\to(E\times F)/G$ is itself a quotient covering for $G$,
even if the action on $F$ has stabilizers. No local compactness or separation is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, pp. 322–323, for the free replacement by a contractible
cover. The extension to any quotient cover is derived here. -/
theorem diagonal_cover : IsQuotientCoveringMap (fun z : E × F ↦ point G z.1 z.2) G := by
  let := hp.toContinuousConstSMul
  refine { isQuotientMap_quotient_mk' with
    continuous_const_smul := fun g ↦ (continuous_const_smul g : Continuous (fun z : E × F ↦ g • z))
    apply_eq_iff_mem_orbit := Quotient.eq
    disjoint := ?_ }
  intro ⟨e, y⟩; obtain ⟨U, hU, h⟩ := hp.disjoint e
  refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt hU, fun g ht ↦ h g ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hga⟩ := ht; exact ⟨_, ⟨a.1, ha, rfl⟩, hga⟩

/-- **The associated bundle projection.** For a principal quotient covering $p:E\to B$
and a space $F$ with a left action of its group, the diagonal orbit of $(e,y)$ projects
to $p(e)$. This is a continuous map from the associated space to the base of the cover.

Source: Derived here for the diagonal quotient of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.G, p. 323 and §4.G, p. 458. -/
def projection : C(Total G E F, B) where
  toFun := Quotient.lift (fun z : E × F ↦ p z.1) (fun _ _ ⟨g, h⟩ ↦
    (congrArg p (congrArg Prod.fst h)).symm.trans (hp.map_smul g))
  continuous_toFun := continuous_quot_lift _ (hp.continuous.comp continuous_fst)

omit [ContinuousConstSMul G F] in
@[simp] theorem projection_point (e : E) (y : F) : projection hp (point G e y) = p e := by rfl

-- Work over one open sheet, without making a global choice of representatives.
private def sheetParam (U : Set E) : U × F → (projection (F := F) hp) ⁻¹' (p '' U) := fun t ↦
  ⟨point G t.1.val t.2, ⟨t.1, t.1.property, rfl⟩⟩
omit [ContinuousConstSMul G F] in
private lemma sheet_bijective {U : Set E} (hi : InjOn p U) :
    Bijective (sheetParam (F := F) hp U) := by
  constructor
  · rintro ⟨⟨e, he⟩, y⟩ ⟨⟨d, hd⟩, z⟩ eq
    obtain ⟨g, hg, hy⟩ := point_eq_iff.mp (congrArg Subtype.val eq)
    have ed := hi he hd ((congrArg p hg.symm).trans (hp.map_smul g))
    have one : g = 1 := hp.isCancelSMul.right_cancel g 1 d (hg.trans (ed.trans (one_smul G d).symm))
    subst g; simp only [one_smul] at hy; exact Prod.ext (Subtype.ext ed) hy.symm
  · rintro ⟨q, hq⟩; obtain ⟨⟨e, y⟩, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨d, hd, eq⟩ := hq; obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp eq
    exact ⟨(⟨d, hd⟩, g • y), Subtype.ext (point_eq_iff.mpr ⟨g, hg, rfl⟩)⟩

private def sheetChart {U : Set E} (ho : IsOpen U) (hi : InjOn p U) :
    U × F ≃ₜ (projection (F := F) hp) ⁻¹' (p '' U) := by
  let f : U × F → E × F := Prod.map Subtype.val id
  have hf : IsOpenMap f := ho.isOpenMap_subtype_val.prodMap IsOpenMap.id
  have hq := (diagonal_cover (F := F) hp).isOpenQuotientMap
  have hc : Continuous f := continuous_subtype_val.prodMap continuous_id
  have c : Continuous (sheetParam (F := F) hp U) :=
    (hq.continuous.comp hc).subtype_mk (fun z ↦ ⟨z.1, z.1.property, rfl⟩)
  have home : IsHomeomorph (sheetParam (F := F) hp U) :=
    ⟨c, (hq.isOpenMap.comp hf).codRestrict _, sheet_bijective hp hi⟩
  exact home.homeomorph _

private def baseChart (hp : IsQuotientCoveringMap p G) {U : Set E} (ho : IsOpen U)
    (hi : InjOn p U) :
    U ≃ₜ p '' U := by
  let f : U → p '' U := fun e ↦ ⟨p e, e, e.2, rfl⟩
  have bij : Bijective f := ⟨fun a b eq ↦ Subtype.ext (hi a.2 b.2 (congrArg Subtype.val eq)),
    fun ⟨_, e, he, rfl⟩ ↦ ⟨⟨e, he⟩, rfl⟩⟩
  have home : IsHomeomorph f :=
    ⟨(hp.continuous.comp continuous_subtype_val).subtype_mk _,
      (hp.isOpenQuotientMap.isOpenMap.comp ho.isOpenMap_subtype_val).codRestrict _, bij⟩
  exact home.homeomorph f

/-- **Local product charts for an associated discrete-group bundle.** For every $b$ in
the base of a principal quotient covering $p:E\to B$, there is an open neighborhood $U$
and a continuous section $s:U\to E$. Sending $(u,y)$ to $[s(u),y]$ gives a homeomorphism
from $U\times F$ onto the inverse image of $U$ in the associated bundle. The fiber can
be any space acted on by the group by homeomorphisms, and can even be empty.

Source: These local charts are derived here from the covering slices of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Proposition 1.40, p. 72, applied to the diagonal quotient on p. 323. -/
theorem exists_chart (b : B) : ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ s : C(U, E),
    (∀ u, p (s u) = u.val) ∧ ∃ h : U × F ≃ₜ (projection (F := F) hp) ⁻¹' U,
      ∀ u y, (h (u, y)).val = point G (s u) y := by
  obtain ⟨e, rfl⟩ := hp.surjective b
  obtain ⟨V, ho, he, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective e
  let a := baseChart hp ho hi
  let s : C(p '' V, E) := ⟨fun x ↦ (a.symm x).val, continuous_subtype_val.comp a.symm.continuous⟩
  refine ⟨p '' V, hp.isOpenQuotientMap.isOpenMap _ ho, ⟨e, he, rfl⟩, s, fun u ↦ ?_,
    (a.symm.prodCongr (Homeomorph.refl F)).trans (sheetChart hp ho hi), fun _ _ ↦ rfl⟩
  exact congrArg Subtype.val (a.apply_symm_apply u)

-- Give a point of the bundle both a chosen lift of its base and its fiber coordinate.
abbrev Pullback := {u : E × Total G E F // p u.1 = projection hp u.2}

private def mark (t : E × F) : Pullback (F := F) hp := ⟨(t.1, point G t.1 t.2), rfl⟩
private def markEquiv : E × F ≃ Pullback (F := F) hp := Equiv.ofBijective (mark hp) (by
  constructor
  · rintro ⟨e, y⟩ ⟨d, z⟩ h
    have ed : e = d := congrArg (fun t ↦ t.val.1) h
    subst d; obtain ⟨g, hg, hy⟩ := point_eq_iff.mp (congrArg (fun t ↦ t.val.2) h)
    have one : g = 1 := hp.isCancelSMul.right_cancel g 1 e (hg.trans (one_smul _ _).symm)
    subst g; exact Prod.ext rfl ((one_smul _ _).symm.trans hy).symm
  · rintro ⟨⟨e, q⟩, eq⟩; obtain ⟨⟨d, z⟩, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp eq
    exact ⟨(e, g • z), Subtype.ext (Prod.ext rfl (point_eq_iff.mpr ⟨g, hg, rfl⟩))⟩)

private lemma continuous_unmark : Continuous (markEquiv (F := F) hp).symm := by
  apply continuous_iff_continuousAt.mpr; intro u
  obtain ⟨V, ho, he, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective u.val.1
  let W : Set (Pullback (F := F) hp) := (fun w ↦ w.val.1) ⁻¹' V
  have wo : IsOpen W := ho.preimage (continuous_fst.comp continuous_subtype_val)
  apply ContinuousOn.continuousAt (s := W) _ (wo.mem_nhds he)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let a := sheetChart (F := F) hp ho hi
  let l : W → projection hp ⁻¹' (p '' V) := fun w ↦
    ⟨w.val.val.2, w.val.val.1, w.property, w.val.property⟩
  have cl : Continuous l :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  apply ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp (a.symm.continuous.comp cl))).congr
  intro w; apply (markEquiv hp).injective
  change markEquiv hp _ = markEquiv hp ((markEquiv hp).symm w.val)
  rw [(markEquiv hp).apply_symm_apply]; apply Subtype.ext; refine Prod.ext ?_ ?_
  · rfl
  obtain ⟨⟨d, z⟩, de⟩ := a.surjective (l w)
  have dz : point G d.val z = w.val.val.2 := congrArg Subtype.val de
  have eq := congrArg (projection hp) dz
  have dd : d.val = w.val.val.1 := hi d.2 w.2 (eq.trans w.val.property.symm)
  change point G w.val.val.1 (a.symm (l w)).2 = w.val.val.2
  rw [← de, a.symm_apply_apply, ← dd]; exact dz

/-- **Pullback of an associated bundle to its principal cover.** For a principal
quotient covering $p:E\to B$ and any $G$-space $F$ whose translations are continuous,
the map $(e,y)\mapsto(e,[e,y])$ identifies $E\times F$ homeomorphically with the
pullback of the associated projection along $p$. In particular, fixing the covering
lift $e$ specifies a unique fiber coordinate $y$.

Source: This pullback trivialization is derived here for the construction in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, pp. 69–70 and §3.G, p. 323. -/
def pullbackChart : E × F ≃ₜ Pullback (F := F) hp where
  toEquiv := markEquiv hp
  continuous_toFun := (continuous_fst.prodMk (diagonal_cover (F := F) hp).continuous).subtype_mk _
  continuous_invFun := continuous_unmark hp

@[simp] theorem pullbackChart_apply (e : E) (y : F) :
    (pullbackChart hp (e, y)).val = (e, point G e y) := by rfl

private def readCoord (e : E) (q : Total G E F) (h : p e = projection hp q) : F :=
  ((pullbackChart hp).symm ⟨(e, q), h⟩).2
private lemma read_point (e : E) (y : F) : readCoord hp e (point G e y) rfl = y :=
  congrArg Prod.snd ((pullbackChart hp).symm_apply_apply (e, y))
private lemma read_of_eq (e : E) (y : F) {q : Total G E F} (h : p e = projection hp q)
    (eq : q = point G e y) : readCoord hp e q h = y := by
  subst q; exact read_point ..
private lemma point_read (e : E) (q : Total G E F) (h : p e = projection hp q) :
    point G e (readCoord hp e q h) = q := by
  let t : Pullback hp := ⟨(e, q), h⟩
  obtain ⟨⟨d, y⟩, eq⟩ := (pullbackChart hp).surjective t
  have pair := congrArg Subtype.val eq
  change (d, point G d y) = (e, q) at pair
  obtain rfl := congrArg Prod.fst pair; obtain rfl := congrArg Prod.snd pair
  rw [read_point]

private abbrev EqMap := {f : C(E, F) // ∀ g : G, ∀ e, f (g • e) = g • f e}

private def graphPoint (f : EqMap (G := G) (E := E) (F := F)) : C(E, Total G E F) :=
  ⟨fun e ↦ point G e (f.val e),
    (diagonal_cover hp).continuous.comp (continuous_id.prodMk f.val.continuous)⟩

private lemma graph_factors (f) : FactorsThrough (graphPoint (F := F) hp f) p := by
  intro e d eq; obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp eq
  exact point_eq_iff.mpr ⟨g, rfl, (f.2 ..).symm⟩

private def descend (f) := hp.toIsQuotientMap.lift (f := ⟨p, hp.continuous⟩)
  (graphPoint (F := F) hp f) (graph_factors hp f)

private lemma descend_eval (f) (e : E) : descend (F := F) hp f (p e) = point G e (f.val e) :=
  DFunLike.congr_fun
    (hp.toIsQuotientMap.lift_comp (f := ⟨p, hp.continuous⟩) _ (graph_factors hp f)) e

/-- **Sections of the associated bundle are equivariant maps.** Let $p:E\to B$ be a principal
quotient covering for $G$, and let $G$ act on the left on $F$ by homeomorphisms. Continuous
sections of $(E\times F)/G\to B$ correspond bijectively to continuous maps $f:E\to F$ satisfying
$f(ge)=g f(e)$. The section associated to $f$ sends $p(e)$ to $[e,f(e)]$. No assumption
that $F$ is discrete, contractible or acted on freely is needed.

Source: This section correspondence is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §3.G, p. 323, using the diagonal left-action convention. -/
def sectionsEquiv : {f : C(E, F) // ∀ g : G, ∀ e, f (g • e) = g • f e} ≃
    {s : C(B, Total G E F) // ∀ b, projection hp (s b) = b} := by
  let read (s : {s : C(B, Total G E F) // ∀ b, projection hp (s b) = b}) : C(E, F) :=
    ⟨fun e ↦ readCoord hp e (s.val (p e)) (s.2 _).symm, continuous_snd.comp
      ((pullbackChart hp).symm.continuous.comp ((continuous_id.prodMk (s.val.continuous.comp
        hp.continuous)).subtype_mk (fun e ↦ (s.2 (p e)).symm)))⟩
  refine ⟨fun f ↦ ⟨descend hp f, fun b ↦ ?_⟩, fun s ↦ ⟨read s, fun g e ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hp.surjective b; rw [descend_eval, projection_point]
  · have eq : point G (g • e) (g • read s e) = s.val (p (g • e)) := by
      rw [hp.map_smul g]; exact (point_eq_iff.mpr ⟨g, rfl, rfl⟩).trans (point_read hp ..)
    exact read_of_eq hp _ _ _ eq.symm
  · intro f; apply Subtype.ext; ext e
    change readCoord hp e (descend hp f (p e)) _ = f.val e
    exact read_of_eq hp _ _ _ (descend_eval hp f e)
  · intro s; apply Subtype.ext; ext b; obtain ⟨e, rfl⟩ := hp.surjective b
    exact (descend_eval hp _ e).trans (point_read hp ..)

theorem sectionsEquiv_apply (f : {f : C(E, F) // ∀ g : G, ∀ e, f (g • e) = g • f e})
    (e : E) : (sectionsEquiv hp f).val (p e) = point G e (f.val e) :=
  descend_eval hp f e

/-- **Coordinates on a fiber of an associated bundle.** Let $p:E\to B$ be a principal quotient
covering for $G$, and let $G$ act on the left on $F$ by homeomorphisms. A lift $e$ of a base
point identifies $F$ homeomorphically with the fiber there by $y\mapsto[e,y]$. Replacing $e$
by $ge$ changes the point represented by $y$ to the one represented at $e$ by $g^{-1}y$.

Source: Derived here from the diagonal action in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, pp. 69–70 and §3.G, p. 323. -/
def fiberChart (e : E) : F ≃ₜ (projection (F := F) hp) ⁻¹' {p e} where
  toFun y := ⟨point G e y, rfl⟩
  invFun q := readCoord hp e q.val q.2.symm
  left_inv y := read_point hp e y
  right_inv q := Subtype.ext (point_read hp e q.val q.2.symm)
  continuous_toFun :=
    ((diagonal_cover hp).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_snd.comp ((pullbackChart hp).symm.continuous.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk (fun q ↦ q.property.symm)))

@[simp] theorem fiberChart_apply (e : E) (y : F) : (fiberChart hp e y).val = point G e y := by rfl

theorem fiberChart_translate (g : G) (e : E) (y : F) :
    (fiberChart hp (g • e) y).val = (fiberChart hp e (g⁻¹ • y)).val :=
  point_eq_iff.mpr ⟨g, rfl, smul_inv_smul ..⟩

-- Charts with a discrete model fiber are evenly covered, including when that fiber is empty.
theorem discreteCover [DiscreteTopology F] : IsCoveringMap (projection (F := F) hp) := by
  intro b; apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F)
  obtain ⟨U, ho, hb, s, hs, a, ha⟩ := exists_chart (F := F) hp b
  refine ⟨inferInstance, U, hb, ho, ho.preimage (projection hp).continuous, a.symm, ?_⟩
  intro q; obtain ⟨⟨u, y⟩, rfl⟩ := a.surjective q
  rw [a.symm_apply_apply, ha, projection_point, hs]

/-- **When the associated projection is a covering.** If the base of the principal
cover is nonempty, the projection of its associated bundle is a covering map exactly
when the given topology on $F$ is discrete. The empty fiber is allowed. This criterion
concerns the associated projection to $B$, not the diagonal orbit map onto the bundle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, pp. 69–70, for the discrete case with the universal cover
and the action of the fundamental group. The version for any principal quotient cover and
the converse for general topological fibers are derived here. -/
theorem covering_iff_discrete [Nonempty B] : IsCoveringMap (projection (F := F) hp) ↔
    DiscreteTopology F := by
  constructor
  · intro hc; obtain ⟨b⟩ := ‹Nonempty B›; obtain ⟨e, rfl⟩ := hp.surjective b
    have := (hc (p e)).1
    exact (fiberChart hp e).discreteTopology_iff.mpr this
  · intro hd; exact discreteCover hp

/-- **Transport in a covering associated to a discrete action.** Suppose a loop in $B$
lifts from $e$ to $ge$ in the given principal cover. In the associated cover with
discrete fiber $F$, forward path lifting sends the coordinate $y$ to $g^{-1}y$ when both
endpoints are read with the same mark $e$. The inverse comes from the diagonal left
action, not a reversal of the traversed path.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, pp. 69–70. The displayed formula is derived here with
forward transport and the diagonal left-action convention of §3.G, p. 323. -/
theorem monodromy_eq [DiscreteTopology F] (e : E) (y : F) (g : G)
    (γ : Path (p e) (p e)) (L : C(unitInterval, E)) (hL : p ∘ L = γ) (h0 : L 0 = e)
    (h1 : L 1 = g • e) :
    (discreteCover hp).monodromy (.mk γ) (fiberChart hp e y) = fiberChart hp e (g⁻¹ • y) := by
  let hc := discreteCover (F := F) hp
  let D : C(unitInterval, Total G E F) := ⟨fun t ↦ point G (L t) y,
    (diagonal_cover hp).continuous.comp (L.continuous.prodMk continuous_const)⟩
  have hd : projection hp ∘ D = γ := hL
  have dz : D 0 = (fiberChart hp e y).val := congrArg (fun u ↦ point G u y) h0
  refine Subtype.ext ((hc.monodromy_eq_apply_one hd dz).trans ?_)
  change point G (L 1) y = point G e (g⁻¹ • y)
  rw [h1]; exact (fiberChart_translate hp g e y)

include hp in
open scoped ContinuousMap in
/-- **Free replacement for the Borel construction.** Suppose $E$ is contractible and
$p:E\to B$ is a quotient covering for $G$. For any $G$-space $F$ with continuous
translations, $E\times F$ has a diagonal covering action and projection onto $F$ is a
homotopy equivalence of the underlying spaces. This projection is equivariant; no
equivariant homotopy inverse is asserted.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, pp. 322–323, for $E\Gamma$, the contractible universal cover
of $B\Gamma$ with its deck action. The version for any contractible principal quotient cover
is derived here. -/
theorem free_replacement [ContractibleSpace E] :
    IsQuotientCoveringMap (fun t : E × F ↦ point G t.1 t.2) G ∧
    ∃ h : E × F ≃ₕ F, (∀ t, h t = t.2) ∧ ∀ (g : G) t, h (g • t) = g • h t := by
  obtain ⟨a⟩ := ContractibleSpace.hequiv_unit E
  exact ⟨diagonal_cover hp, (a.prodCongr (ContinuousMap.HomotopyEquiv.refl F)).trans
    (Homeomorph.uniqueProd Unit F).toHomotopyEquiv, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

section Cosets
variable [TopologicalSpace G] [DiscreteTopology G] (H : Subgroup G)

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma fixes_coset (g : G) : g • ((1 : G) : G ⧸ H) = (↑(1 : G) : G ⧸ H) ↔ g ∈ H := by
  change ((g * 1 : G) : G ⧸ H) = (1 : G) ↔ _
  rw [mul_one, QuotientGroup.eq]; simp

private def intoCosets : MulAction.orbitRel.Quotient H E → Total G E (G ⧸ H) :=
  Quotient.lift (fun e ↦ point G e ((1 : G) : G ⧸ H)) (fun _ _ ⟨g, h⟩ ↦
    point_eq_iff.mpr ⟨g.val, h, (fixes_coset H g.val).mpr g.property⟩)

omit [TopologicalSpace E] [TopologicalSpace G] [DiscreteTopology G] in
private lemma onto_cosets : Surjective (intoCosets (E := E) H) := by
  rintro ⟨e, c⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨Quotient.mk _ (g⁻¹ • e), point_eq_iff.mpr ⟨g⁻¹, rfl, ?_⟩⟩
  change (↑(g⁻¹ * g) : G ⧸ H) = _; rw [inv_mul_cancel]

variable [ContinuousConstSMul G E] in
/-- **Coset fibers recover intermediate coverings.** Let a discrete group $G$ act by
homeomorphisms on $E$, and let $H$ be any subgroup, not necessarily normal. The space of
$H$-orbits of $E$ is homeomorphic to $(E\times G/H)/G$. The orbit of $e$ corresponds to
$[e,H]$; the class $[e,gH]$ corresponds back to the $H$-orbit of $g^{-1}e$. The application
over a principal covering of $B$ is `subgroup_cover`.

Source: This comparison is derived here from the associated permutation cover in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, pp. 69–70, and the orbit covering on p. 72. -/
def cosetHomeomorph : MulAction.orbitRel.Quotient H E ≃ₜ Total G E (G ⧸ H) := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let q := Quotient.mk (MulAction.orbitRel H E)
  let c : G ⧸ H := (1 : G)
  let k (e : E) := (e, c)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hk : IsOpenMap k := by
    intro U hU
    have eq : k '' U = U ×ˢ {c} := by ext ⟨e, y⟩; simp [k, eq_comm]
    rw [eq]; exact hU.prod (isOpen_discrete _)
  have hd := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E × (G ⧸ H))
  have cont : Continuous (intoCosets (E := E) H) := hq.continuous_iff.mpr
    (hd.continuous.comp (continuous_id.prodMk continuous_const))
  have op : IsOpenMap (intoCosets (E := E) H) :=
    IsOpenMap.of_comp hq.continuous hq.surjective (hd.isOpenMap.comp hk)
  have inj : Injective (intoCosets (E := E) H) := by
    rintro ⟨e⟩ ⟨d⟩ eq; obtain ⟨g, he, hc⟩ := point_eq_iff.mp eq
    exact Quotient.sound ⟨⟨g, (fixes_coset H g).mp hc⟩, he⟩
  exact (show IsHomeomorph (intoCosets (E := E) H) from ⟨cont, op, inj, onto_cosets H⟩).homeomorph _

variable [ContinuousConstSMul G E]

theorem cosetHomeomorph_orbit (e : E) : cosetHomeomorph (E := E) H (Quotient.mk _ e) =
    point G e ((1 : G) : G ⧸ H) := by rfl

theorem cosetHomeomorph_symm_point (e : E) (g : G) :
    (cosetHomeomorph (E := E) H).symm (point G e (g : G ⧸ H)) = Quotient.mk _ (g⁻¹ • e) := by
  apply (cosetHomeomorph (E := E) H).injective
  rw [(cosetHomeomorph (E := E) H).apply_symm_apply, cosetHomeomorph_orbit]
  apply point_eq_iff.mpr; refine ⟨g, smul_inv_smul .., ?_⟩
  change (↑(g * 1) : G ⧸ H) = _; rw [mul_one]

omit [ContinuousConstSMul G E] in
include hp in
/-- **Projection from subgroup orbits is a covering.** Let $p:E\to B$ be a principal
covering with discrete group $G$. For any subgroup $H$, the map $E/H\to B$ sending
the $H$-orbit of $e$ to $p(e)$ is a covering, with no normality, finite-index or
local-connectedness requirement.

Source: Derived here from the associated permutation cover in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, pp. 69–70, and Proposition 1.40, p. 72. -/
theorem subgroup_cover : ∃ q : C(MulAction.orbitRel.Quotient H E, B),
    IsCoveringMap q ∧ ∀ e, q (Quotient.mk _ e) = p e := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete _)
  have := hp.toContinuousConstSMul
  let h := cosetHomeomorph (E := E) H
  exact ⟨(projection hp).comp ⟨h, h.continuous⟩, (discreteCover hp).comp_homeomorph h,
    fun e ↦ congrArg (projection (F := G ⧸ H) hp) (cosetHomeomorph_orbit H e)⟩

end Cosets
end AssociatedCover
