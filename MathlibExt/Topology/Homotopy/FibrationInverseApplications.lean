/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.FibrationInverse
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Pulling back a rectified equivalence and rigidity for coverings

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 7, §5, p. 52;
  Chapter 3, §§2–3, pp. 22–23.
-/

public noncomputable section

open CategoryTheory ContinuousMap Set Topology
open scoped MonoidalCategory unitInterval

namespace TopCat.FibrationInverse

universe u
variable {D E B A : TopCat.{u}} (p : D ⟶ B) (q : E ⟶ B)

private abbrev Pb (a : A ⟶ B) (p : D ⟶ B) := ↥(pullbackCone a p).pt

private def induced (a : A ⟶ B) (f : C(D, E)) (hf : ∀ x, q (f x) = p x) :
    C(Pb a p, Pb a q) :=
  ⟨fun z => ⟨(z.val.1, f z.val.2), z.2.trans (hf _).symm⟩,
    (continuous_subtype_val.fst.prodMk (f.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩

private lemma restrictHomotopy (a : A ⟶ B) (f : C(D, E)) (hf : ∀ x, q (f x) = p x)
    (g : C(E, D)) (hg : ∀ y, p (g y) = q y)
    (H : (g.comp f).HomotopicWith (.id D) (fun k => ∀ x, p (k x) = p x)) :
    ((induced q p a g hg).comp (induced p q a f hf)).HomotopicWith (.id (Pb a p))
      (fun k => ∀ z, (k z).val.1 = z.val.1) := by
  obtain ⟨K⟩ := H
  refine ⟨{ toFun s := ⟨(s.2.val.1, K (s.1, s.2.val.2)), s.2.2.trans (K.prop _ _).symm⟩
            continuous_toFun := (continuous_snd.subtype_val.fst.prodMk (K.continuous.comp
              (continuous_fst.prodMk continuous_snd.subtype_val.snd))).subtype_mk _
            map_zero_left := fun z => Subtype.ext (Prod.ext (by rfl) (K.apply_zero z.val.2))
            map_one_left := fun z => Subtype.ext (Prod.ext (by rfl) (K.apply_one z.val.2))
            prop' := fun _ _ => rfl }⟩

/-- **A total homotopy equivalence between fibrations remains one after every base change.**
Pull back both fibrations along the same arbitrary map. The induced map on their strict
pullbacks, leaving the new base coordinate fixed, is a homotopy equivalence. Its inverse
and both inverse homotopies may also be taken over that coordinate.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 7, §5, first proposition, p. 52. The conclusion for arbitrary base changes of a
fixed map of fibrations, without surjectivity assumptions, is derived here. -/
theorem equivalence_after_base_change
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    (hq : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) q)
    (f : D ≃ₕ E) (hf : ∀ x, q (f x) = p x) (a : A ⟶ B) :
    ∃ e : {z : A × D // a z.1 = p z.2} ≃ₕ {z : A × E // a z.1 = q z.2},
      (∀ z, (e z).val = (z.val.1, f z.val.2)) ∧ (∀ z, (e.invFun z).val.1 = z.val.1) ∧
      (e.invFun.comp e.toFun).HomotopicWith (.id _) (fun k => ∀ z, (k z).val.1 = z.val.1) ∧
      (e.toFun.comp e.invFun).HomotopicWith (.id _) (fun k => ∀ z, (k z).val.1 = z.val.1) := by
  obtain ⟨g, _, hg, L, R⟩ := rectify_inverse p q hp hq f.toFun hf f.invFun f.left_inv f.right_inv
  have l := restrictHomotopy p q a f.toFun hf g hg L
  have r := restrictHomotopy q p a g hg f.toFun hf R
  exact ⟨⟨induced p q a f.toFun hf, induced q p a g hg, l.map (·.toHomotopy),
    r.map (·.toHomotopy)⟩, fun _ => rfl, fun _ => rfl, l, r⟩

private theorem rigid (p : E ⟶ B) (fib : ∀ b : B, TotallyDisconnectedSpace (p ⁻¹' {b}))
    (k : C(E, E)) (H : k.HomotopicWith (.id E) (fun m => ∀ x, p (m x) = p x)) (x : E) :
    k x = x := by
  obtain ⟨H⟩ := H
  let track : C(I, p ⁻¹' {p x}) := ⟨fun t => ⟨H (t, x), H.prop t x⟩,
    (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have := fib (p x)
  have same := (isPreconnected_range track.continuous).subsingleton (mem_range_self 0)
    (mem_range_self 1)
  exact (H.apply_zero x).symm.trans ((congrArg Subtype.val same).trans (H.apply_one x))

/-- **Rigidity of homotopy equivalences over fibrations with totally disconnected fibers.**
If a base-preserving map of fibrations is a homotopy equivalence on total spaces and
all fibers of both projections are totally disconnected, the given map is a homeomorphism.
No discreteness, connectedness of the base, or uniqueness of path lifts is assumed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 7, §5, first proposition, p. 52. Rigidity via the constant tracks in totally
disconnected fibers, without surjectivity of the projections, is derived here. -/
theorem isHomeomorph_of_disconnected_fibers
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    (hq : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) q)
    (dp : ∀ b : B, TotallyDisconnectedSpace (p ⁻¹' {b}))
    (dq : ∀ b : B, TotallyDisconnectedSpace (q ⁻¹' {b}))
    (f : D ≃ₕ E) (hf : ∀ x, q (f x) = p x) : IsHomeomorph f := by
  obtain ⟨g, _, _, l, r⟩ := rectify_inverse p q hp hq f.toFun hf f.invFun f.left_inv f.right_inv
  let e : D ≃ₜ E :=
    { toFun := f, invFun := g, left_inv := rigid p dp _ l, right_inv := rigid q dq _ r
      continuous_toFun := f.toFun.continuous, continuous_invFun := g.continuous }
  exact e.isHomeomorph

private lemma coveringLifts {p : E ⟶ B} (hp : IsCoveringMap p) (W : TopCat.{u}) :
    HasLiftingProperty (ι₀ (X := W)) p := by
  constructor; intro a b sq
  let H : C(I × W, B) := b.hom.comp ⟨fun z => (z.2, TopCat.I.homeomorph.symm z.1),
    continuous_snd.prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst)⟩
  have he (x : W) : H (0, x) = p (a x) := (ConcreteCategory.congr_hom sq.w x).symm
  let L := hp.liftHomotopy H a.hom he
  let l : W ⊗ TopCat.I ⟶ E := ofHom (L.comp ⟨fun z => (TopCat.I.homeomorph z.2, z.1),
    (TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk continuous_fst⟩)
  refine CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ (hp.liftHomotopy_zero H a.hom he),
    ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  exact congrFun (hp.liftHomotopy_lifts H a.hom he) (TopCat.I.homeomorph z.2, z.1)

/-- **A homotopy equivalence of total spaces over a common covering base is a homeomorphism.**
A map between covering spaces commuting with their projections cannot be an ordinary
homotopy equivalence without being a homeomorphism. In particular, no connectedness
or universal-cover hypothesis is needed.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §§2–3, pp. 22–23, and Chapter 7, §5, p. 52. The rigidity criterion for
arbitrary covering maps over the same base is derived here. -/
theorem isHomeomorph_of_covering (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (f : D ≃ₕ E) (hf : ∀ x, q (f x) = p x) : IsHomeomorph f := by
  apply isHomeomorph_of_disconnected_fibers p q (coveringLifts hp) (coveringLifts hq) _ _ f hf
  · intro b; have := (hp b).discreteTopology_fiber; infer_instance
  · intro b; have := (hq b).discreteTopology_fiber; infer_instance

end TopCat.FibrationInverse
