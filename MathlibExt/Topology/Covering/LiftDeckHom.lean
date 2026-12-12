/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalHomotopy
import MathlibExt.Topology.Covering.Lemmas

/-!
# Equivariance of lifts and the deck groups of universal covers

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Propositions 1.30, 1.34 and 1.39, pp. 60, 62 and 71,
  and Exercise 8, p. 79. Page numbers are printed pages.
-/

public noncomputable section

open Function ContinuousMap
open scoped unitInterval

namespace IsCoveringMap

variable {E X D Y : Type*} [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace Y]
  {p : E → X} {q : D → Y} {f : X → Y}

section DeckMap

variable [ConnectedSpace E] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
  (hq : IsCoveringMap q) (F : C(E, D)) (hF : ∀ z, q (F z) = f (p z))

include hq hF in
private lemma existsUnique_transfer (a : deck p) :
    ∃! b : deck q, ∀ z, b • F z = F (a • z) :=
  hq.existsUnique_deck_between_lifts F (F.comp (ContinuousMap.ofClass (a : E ≃ₜ E)))
    (funext fun z => (hF z).trans ((congrArg f (deck.proj_smul a z)).symm.trans (hF _).symm))

/-- **The deck homomorphism determined by a chosen lift.**
Suppose $F:E\to D$ lies over $f:X\to Y$ with respect to maps $p:E\to X$ and $q:D\to Y$.
If $E$ is connected and nonempty and $q$ is a covering with simply connected, locally
path-connected total space, there is a homomorphism from the deck group of $p$ to that of
$q$. It takes $a$ to the unique transformation $b$ satisfying $F(a z)=b F(z)$ for all $z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Propositions 1.34 and 1.39, pp. 62 and 71, for uniqueness
of lifts and the universal cover's deck action. This homomorphism for a specified lift is
derived here. -/
def liftDeckHom : deck p →* deck q where
  toFun a := (hq.existsUnique_transfer F hF a).exists.choose
  map_one' := ((hq.existsUnique_transfer F hF 1).unique
    ((hq.existsUnique_transfer F hF 1).exists.choose_spec) (by intro z; simp))
  map_mul' a b := by
    let U := fun a => (hq.existsUnique_transfer F hF a).exists.choose
    have law (a : deck p) (z : E) : U a • F z = F (a • z) :=
      (hq.existsUnique_transfer F hF a).exists.choose_spec z
    exact (hq.existsUnique_transfer F hF (a * b)).unique (law _)
      (fun z => by rw [mul_smul, law, law, mul_smul])

lemma liftDeckHom_smul (a : deck p) (z : E) :
    hq.liftDeckHom F hF a • F z = F (a • z) :=
  (hq.existsUnique_transfer F hF a).exists.choose_spec z

/-- **Changing the chosen lift conjugates its deck homomorphism.**
Let the source of a lift be nonempty and connected, and the target covering have simply
connected, locally path-connected total space. Postcomposing with a target deck
transformation $c$ conjugates the deck homomorphism: the value $b$ becomes $c b c^{-1}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.39, p. 71, for deck transformations of
the universal cover. The change-of-lift formula is derived here. -/
theorem liftDeckHom_translate (c : deck q) (a : deck p) :
    hq.liftDeckHom ((ContinuousMap.ofClass (c : D ≃ₜ D)).comp F)
      (fun z => (deck.proj_smul c _).trans (hF z)) a = c * hq.liftDeckHom F hF a * c⁻¹ := by
  let z := Classical.arbitrary E
  apply hq.deck_eq_of_smul_eq (e := c • F z)
  apply (hq.liftDeckHom_smul ((ContinuousMap.ofClass (c : D ≃ₜ D)).comp F) _ a z).trans
  rw [mul_smul, inv_smul_smul, mul_smul, hq.liftDeckHom_smul]
  rfl

end DeckMap

variable [TopologicalSpace X]

-- Uniqueness of path lifting transports a deck intertwining relation from the initial
-- time to the final time. The two tracks have identical projections for the entire path.
private lemma commute_endpoint [PreconnectedSpace E] [Nonempty E] (hp : IsCoveringMap p)
    {u : C(X, X)} {U : C(E, E)} {k : deck p} (H : u.Homotopy (.id X))
    (K : U.Homotopy (ContinuousMap.ofClass (k : E ≃ₜ E)))
    (hK : ∀ t z, p (K (t, z)) = H (t, p z)) (a b : deck p) (h : ∀ z, b • U z = U (a • z)) :
    b * k = k * a := by
  let z := Classical.arbitrary E
  apply hp.deck_eq_of_smul_eq (e := z)
  have eq : (fun t : I => b • K (t, z)) = fun t : I => K (t, a • z) := by
    refine hp.eq_of_comp_eq ((b : E ≃ₜ E).continuous.comp (K.continuous.comp
      (continuous_id.prodMk continuous_const))) (K.continuous.comp
      (continuous_id.prodMk continuous_const)) ?_ 0 ?_
    · funext t; change p (b • K (t, z)) = p (K (t, a • z))
      rw [deck.proj_smul b _, hK, hK, deck.proj_smul a z]
    · rw [K.apply_zero, K.apply_zero, h]
  rw [mul_smul, mul_smul]
  have h₁ := congrFun eq 1
  change b • K (1, z) = K (1, a • z) at h₁
  rw [K.apply_one, K.apply_one] at h₁; exact h₁

/-- **A lift of a base homotopy equivalence identifies the two deck groups.**
Let $p:E\to X$ and $q:D\to Y$ be coverings with simply connected, locally path-connected
total spaces. For every lift $F$ of a homotopy equivalence $f:X\to Y$ along $p$ and $q$,
the homomorphism defined by $F$ on deck transformations is bijective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 8, p. 79, poses homotopy equivalence of the total
spaces; Proposition 1.39, p. 71, identifies the universal cover's deck group in terms
of the fundamental group. Equivariance for the specified lift is derived here. -/
theorem bijective_liftDeckHom [SimplyConnectedSpace E] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) (F : C(E, D))
    (hF : ∀ z, q (F z) = e (p z)) : Bijective (hq.liftDeckHom F hF) := by
  obtain ⟨T, _, hG⟩ := hp.homotopyEquiv_of_lift hq e F hF
  let G := T.invFun
  let forward := hq.liftDeckHom F hF
  let backward := hp.liftDeckHom G hG
  obtain ⟨k, K, hK⟩ := hp.exists_deck_homotopy e.left_inv.some (G.comp F)
    (fun z => (hG _).trans (congrArg e.symm (hF z)))
  obtain ⟨j, J, hJ⟩ := hq.exists_deck_homotopy e.right_inv.some (F.comp G)
    (fun z => (hF _).trans (congrArg e (hG z)))
  have left (a : deck p) : backward (forward a) * k = k * a :=
    hp.commute_endpoint _ K hK a _ (fun z => (hp.liftDeckHom_smul G hG (forward a) (F z)).trans
      (congrArg G (hq.liftDeckHom_smul F hF a z)))
  have right (c : deck q) : forward (backward c) * j = j * c :=
    hq.commute_endpoint _ J hJ c _ (fun z => (hq.liftDeckHom_smul F hF (backward c) (G z)).trans
      (congrArg F (hp.liftDeckHom_smul G hG c z)))
  change Bijective forward
  constructor
  · intro a b h; apply mul_left_cancel (a := k); rw [← left, ← left, h]
  · intro c; refine ⟨backward (j⁻¹ * c * j), ?_⟩; apply mul_right_cancel (b := j)
    rw [right]; simp [← mul_assoc]

/-- **A lifted homotopy equivalence is a homeomorphism on corresponding fibers.**
Let $F:E\to D$ be a lift of a homotopy equivalence $e:X\to Y$ between coverings with
simply connected, locally path-connected total spaces. For each $x\in X$, the restriction
of $F$ gives a homeomorphism from the fiber over $x$ to the fiber over $e(x)$. This
assertion on fibers does not require $F$ to be a homeomorphism of total spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 8, p. 79, poses the homotopy equivalence of the
total spaces; Proposition 1.39, p. 71, describes the universal cover's deck action.
The homeomorphisms on individual fibers of the given lift are derived here. -/
def liftFiberHomeomorph [SimplyConnectedSpace E] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) (F : C(E, D))
    (hF : ∀ z, q (F z) = e (p z)) (x : X) : (p ⁻¹' {x}) ≃ₜ (q ⁻¹' {e x}) := by
  have := (hp x).discreteTopology_fiber
  have := (hq (e x)).discreteTopology_fiber
  let m (a : p ⁻¹' {x}) : q ⁻¹' {e x} := ⟨F a, (hF a).trans (congrArg e a.property)⟩
  apply Equiv.toHomeomorphOfDiscrete (Equiv.ofBijective m ?_)
  have bij := hp.bijective_liftDeckHom hq e F hF
  constructor
  · intro a b hab
    obtain ⟨g, hg⟩ := hp.exists_deck_smul_eq (a.property.trans b.property.symm)
    have fixes : hq.liftDeckHom F hF g • F a = (1 : deck q) • F a := by
      rw [hq.liftDeckHom_smul, hg, one_smul]; exact (congrArg Subtype.val hab).symm
    have : g = 1 := bij.1 ((hq.deck_eq_of_smul_eq fixes).trans (map_one _).symm)
    rw [this, one_smul] at hg; exact Subtype.ext hg
  · intro b
    obtain ⟨T, _, hG⟩ := hp.homotopyEquiv_of_lift hq e F hF
    have hb : e.symm (e x) ∈ Set.range p := ⟨T.symm b, (hG b).trans (congrArg e.symm b.property)⟩
    obtain ⟨a, ha⟩ := hp.isClopen_range.connectedComponent_subset hb
      (pathComponent_subset_component _ ⟨e.left_inv.some.evalAt x⟩)
    obtain ⟨d, hd⟩ := hq.exists_deck_smul_eq (((hF a).trans (congrArg e ha)).trans b.property.symm)
    obtain ⟨g, rfl⟩ := bij.2 d
    exact ⟨⟨g • a, (deck.proj_smul g a).trans ha⟩,
      Subtype.ext ((hq.liftDeckHom_smul F hF g a).symm.trans hd)⟩

lemma liftFiberHomeomorph_apply [SimplyConnectedSpace E] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₕ Y) (F : C(E, D))
    (hF : ∀ z, q (F z) = e (p z)) (x : X) (z : p ⁻¹' {x}) :
    (hp.liftFiberHomeomorph hq e F hF x z).val = F z := by rfl

end IsCoveringMap
