/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Homeomorphisms of orbit covers and conjugacy of the acting subgroups

Let two subgroups of the self-homeomorphisms of a space act by evaluation. A homeomorphism
conjugating one subgroup onto the other descends to the orbit spaces. Conversely, if the orbit
projections are coverings and the common total space is simply connected and locally
path-connected, every homeomorphism downstairs lifts to a conjugating homeomorphism upstairs.
The lift is unique once its value over one point is prescribed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Propositions 1.33–1.34, pp. 61–62, and Exercise 29, p. 82. Page numbers here are those of
  that edition.
-/

open Function Topology MulAction

noncomputable section

namespace Homeomorph

variable {Y : Type*} [TopologicalSpace Y]

private abbrev Q (H : Subgroup (Y ≃ₜ Y)) := orbitRel.Quotient H Y
private abbrev proj (H : Subgroup (Y ≃ₜ Y)) : Y → Q H := Quotient.mk _

variable (H K : Subgroup (Y ≃ₜ Y))

private lemma proj_iff {a b : Y} : proj H a = proj H b ↔ ∃ g : H, g.val b = a := Quotient.eq''

private lemma proj_act (g : H) (y : Y) : proj H (g.val y) = proj H y := (proj_iff H).mpr ⟨g, rfl⟩

private lemma liftMarked [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hp : IsCoveringMap (proj H)) (hq : IsCoveringMap (proj K)) (f : Q H ≃ₜ Q K)
    {a b : Y} (hab : f (proj H a) = proj K b) :
    ∃ F : Y ≃ₜ Y, F a = b ∧ proj K ∘ F = f ∘ proj H := by
  let p : C(Y, Q H) := ⟨proj H, hp.continuous⟩
  let q : C(Y, Q K) := ⟨proj K, hq.continuous⟩
  obtain ⟨A, ⟨hA, hpA⟩, _⟩ :=
    hq.existsUnique_continuousMap_lifts ((f : C(Q H, Q K)).comp p) a b hab.symm
  obtain ⟨B, ⟨hB, hpB⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ((f.symm : C(Q K, Q H)).comp q) b a (f.symm_apply_eq.mpr hab.symm).symm
  have h1 (z) : proj K (A z) = f (proj H z) := congrFun hpA z
  have h2 (z) : proj H (B z) = f.symm (proj K z) := congrFun hpB z
  have l : LeftInverse B A := congrFun (hp.eq_of_comp_eq (g₁ := B ∘ A) (g₂ := id)
    (B.continuous.comp A.continuous) continuous_id
    (funext fun z ↦ (h2 (A z)).trans (by rw [h1, f.symm_apply_apply]; rfl)) a
    (by change B (A a) = a; rw [hA, hB]))
  have r : RightInverse B A := congrFun (hq.eq_of_comp_eq (g₁ := A ∘ B) (g₂ := id)
    (A.continuous.comp B.continuous) continuous_id
    (funext fun z ↦ (h1 (B z)).trans (by rw [h2, f.apply_symm_apply]; rfl)) b
    (by change A (B b) = b; rw [hB, hA]))
  exact ⟨⟨⟨A, B, l, r⟩, A.continuous, B.continuous⟩, hA, hpA⟩

-- A map over the orbit projection agrees everywhere with the group element matching it at a.
private lemma mem_group [PreconnectedSpace Y] (hp : IsCoveringMap (proj H)) (a : Y) (g : Y ≃ₜ Y)
    (hg : ∀ y, proj H (g y) = proj H y) : g ∈ H := by
  obtain ⟨k, hk⟩ := (proj_iff H).mp (hg a)
  have he := hp.eq_of_comp_eq (g₁ := k.val) (g₂ := g) k.val.continuous g.continuous
    (funext fun y ↦ (proj_act H k y).trans (hg y).symm) a hk
  exact (Homeomorph.ext (congrFun he) : k.val = g) ▸ k.property

private lemma conj_le [PreconnectedSpace Y] (hq : IsCoveringMap (proj K)) (a : Y)
    (f : Q H ≃ₜ Q K) (F : Y ≃ₜ Y) (h : ∀ y, proj K (F y) = f (proj H y)) :
    H.map (MulAut.conj F).toMonoidHom ≤ K := by
  rintro _ ⟨g, hg, rfl⟩
  apply mem_group K hq a
  intro y
  change proj K (F (g (F.symm y))) = proj K y
  rw [h, proj_act H ⟨g, hg⟩, ← h, F.apply_symm_apply]

private lemma conjugates [PreconnectedSpace Y] (hp : IsCoveringMap (proj H))
    (hq : IsCoveringMap (proj K)) (a : Y) (f : Q H ≃ₜ Q K) (F : Y ≃ₜ Y)
    (h : proj K ∘ F = f ∘ proj H) : H.map (MulAut.conj F).toMonoidHom = K := by
  have h' (y : Y) : proj H (F.symm y) = f.symm (proj K y) := by
    apply f.injective
    rw [f.apply_symm_apply]
    exact (congrFun h (F.symm y)).symm.trans (congrArg (proj K) (F.apply_symm_apply y))
  apply le_antisymm (conj_le H K hq a f F (congrFun h))
  intro g hg
  have hm := conj_le K H hp a f.symm F.symm h' (Subgroup.mem_map_of_mem _ hg)
  refine ⟨(MulAut.conj F.symm) g, hm, ?_⟩
  apply Homeomorph.ext
  intro y
  change F (F.symm (g (F (F.symm y)))) = g y
  simp

/-- **A conjugating homeomorphism descends to the orbit spaces.** Suppose $H,K$ are subgroups
of the group of self-homeomorphisms of $Y$ and $F$ is a homeomorphism with $FHF^{-1}=K$.
There is a homeomorphism $Y/H\to Y/K$ sending the orbit of $y$ to the orbit of $F(y)$ for
every $y\in Y$. No freeness or covering hypothesis is required for this direction.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=91),
online edition, §1.3, Exercise 29, p. 82. Descent for covering space actions is one direction
of the criterion posed as an exercise there; the unrestricted representative formula is
derived here. -/
public theorem exists_orbitHomeomorph_of_conjugate (F : Y ≃ₜ Y)
    (hg : H.map (MulAut.conj F).toMonoidHom = K) :
    ∃ f : orbitRel.Quotient H Y ≃ₜ orbitRel.Quotient K Y,
      ∀ y : Y, f (Quotient.mk (orbitRel H Y) y) = Quotient.mk (orbitRel K Y) (F y) := by
  have hr (a b : Y) : orbitRel H Y a b ↔ orbitRel K Y (F a) (F b) := by
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨⟨(MulAut.conj F) g.val, hg ▸ Subgroup.mem_map_of_mem _ g.property⟩, ?_⟩
      change F (g.val (F.symm (F b))) = F (g.val b)
      rw [F.symm_apply_apply]
    · rintro ⟨k, hk⟩
      have hm : k.val ∈ H.map (MulAut.conj F).toMonoidHom := hg.symm ▸ k.property
      obtain ⟨g, hg', hkg⟩ := hm
      refine ⟨⟨g, hg'⟩, F.injective ?_⟩
      change k.val (F b) = F a at hk
      rw [← hkg] at hk
      change F (g (F.symm (F b))) = F a at hk
      simpa using hk
  let e := Quotient.congr F.toEquiv hr
  have hf (y : Y) : e (proj H y) = proj K (F y) := rfl
  have hi (y : Y) : e.symm (proj K y) = proj H (F.symm y) :=
    e.symm_apply_eq.mpr (by rw [hf, F.apply_symm_apply])
  let f : Q H ≃ₜ Q K := ⟨e,
    isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp F.continuous),
    isQuotientMap_quotient_mk'.continuous_iff.mpr (by
      change Continuous (fun y ↦ e.symm (proj K y))
      simp_rw [hi]
      exact continuous_quotient_mk'.comp F.symm.continuous)⟩
  exact ⟨f, hf⟩

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  (hp : IsCoveringMap (Quotient.mk (orbitRel H Y)))
  (hq : IsCoveringMap (Quotient.mk (orbitRel K Y)))
include hp hq

/-- **A marked lift of an orbit-space homeomorphism conjugates the two acting subgroups.**
Let $H,K\le\operatorname{Homeo}(Y)$ have covering orbit projections $p_H,p_K$, where $Y$ is
simply connected and locally path-connected. Given a homeomorphism $f:Y/H\to Y/K$ and points
$a,b\in Y$ with $f(p_H(a))=p_K(b)$, there is a unique homeomorphism $F:Y\to Y$ sending $a$ to
$b$, satisfying $p_K F=f p_H$ and conjugating $H$ onto $K$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=91),
online edition, §1.3, Exercise 29, p. 82, poses the unmarked equivalence for covering space
actions. The prescribed lift, uniqueness and conjugacy for that lift are derived here. -/
public theorem existsUnique_conjugatingLift (f : orbitRel.Quotient H Y ≃ₜ orbitRel.Quotient K Y)
    {a b : Y} (hab : f (Quotient.mk _ a) = Quotient.mk _ b) :
    ∃! F : Y ≃ₜ Y, F a = b ∧ Quotient.mk (orbitRel K Y) ∘ F = f ∘ Quotient.mk (orbitRel H Y) ∧
      H.map (MulAut.conj F).toMonoidHom = K := by
  obtain ⟨F, hF, hpF⟩ := liftMarked H K hp hq f hab
  refine ⟨F, ⟨hF, hpF, conjugates H K hp hq a f F hpF⟩, fun G ⟨hG, hpG, _⟩ ↦ ?_⟩
  exact Homeomorph.ext (congrFun (hq.eq_of_comp_eq G.continuous F.continuous
    (hpG.trans hpF.symm) a (hG.trans hF.symm)))

/-- **Orbit covers of a simply connected space are homeomorphic exactly for conjugate groups.**
Let $Y$ be a simply connected, locally path-connected space and let $H,K$ be subgroups of its
self-homeomorphism group. If the orbit projections to $Y/H$ and $Y/K$ are covering maps, the
two orbit spaces are homeomorphic if and only if some $F\in\operatorname{Homeo}(Y)$ satisfies
$FHF^{-1}=K$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=91),
online edition, §1.3, Exercise 29, p. 82, poses this criterion for covering space actions.
Here it suffices to assume the two orbit projections are covering maps. -/
public theorem orbitQuotient_homeomorphic_iff_conjugate :
    Nonempty (orbitRel.Quotient H Y ≃ₜ orbitRel.Quotient K Y) ↔
      ∃ F : Y ≃ₜ Y, H.map (MulAut.conj F).toMonoidHom = K := by
  constructor
  · rintro ⟨f⟩
    let a := Classical.arbitrary Y
    obtain ⟨b, hb⟩ := Quotient.exists_rep (f (proj H a))
    obtain ⟨F, ⟨_, _, hF⟩, _⟩ := existsUnique_conjugatingLift H K hp hq f hb.symm
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩
    obtain ⟨f, _⟩ := exists_orbitHomeomorph_of_conjugate H K F hF
    exact ⟨f⟩

end Homeomorph

end
