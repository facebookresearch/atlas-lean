/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-!
# Mapping tori of homeomorphisms

We use the initial-to-terminal gluing convention. An integer moves time forward and applies
the same iterate to the fibre. The compact time strip gives the usual quotient with its end
identifications; local time lifts give product charts for the projection to the circle. No
separation, local compactness or connectedness is imposed on the fibre.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Proposition 1.40(a), p. 72; §2.2, Example 2.48, p. 151; §4.2, Example 4.43, p. 377.
  Page numbers here are those of that edition.
-/

open Set Function Topology Filter unitInterval

noncomputable section

namespace Topology.MappingTorus

variable {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)

private def shift (k : ℤ) : (ℝ × X) ≃ₜ (ℝ × X) := (Homeomorph.addLeft (k : ℝ)).prodCongr (h ^ k)

@[instance_reducible] private def action : AddAction ℤ (ℝ × X) where
  vadd k z := shift h k z
  zero_vadd z := by
    apply Prod.ext
    · change (0 : ℤ) + (z.1 : ℝ) = z.1; simp
    · change (h ^ (0 : ℤ)) z.2 = z.2; simp
  add_vadd k l z := by
    apply Prod.ext
    · change ((k + l : ℤ) : ℝ) + z.1 = (k : ℝ) + ((l : ℝ) + z.1)
      push_cast
      ring
    · change (h ^ (k + l)) z.2 = (h ^ k) ((h ^ l) z.2)
      rw [zpow_add]
      rfl

end Topology.MappingTorus

/-- **Mapping torus of a homeomorphism.**
For a homeomorphism $h:X\to X$, take the orbit space of $\mathbb R\times X$ under the integer
action $k\cdot(t,x)=(t+k,h^k(x))$. It models the time cylinder with $(0,x)$ glued to $(1,h(x))$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the cylinder quotient of a self-map. The
real-time orbit model for invertible maps is derived here. -/
public def Topology.MappingTorus {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) :=
  @AddAction.orbitRel.Quotient ℤ (ℝ × X) _ (MappingTorus.action h)

namespace Topology.MappingTorus

variable {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)

/-- **Quotient topology of the real-time mapping torus.**
A subset of the mapping torus is open exactly when its inverse image in $\mathbb R\times X$
is open under the orbit projection.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the topology of the end-glued cylinder.
The equivalent real-time quotient topology for a homeomorphism is derived here. -/
@[no_expose] public instance instTopology : TopologicalSpace (MappingTorus h) := by
  unfold MappingTorus
  infer_instance

/-- **Projection from real time onto a mapping torus.**
A point $(t,x)$ of $\mathbb R\times X$ maps continuously to its integer orbit in the mapping
torus of $h:X\to X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the end-glued mapping torus; the real-time
projection for a homeomorphism is derived here. -/
public def projection : C(ℝ × X, MappingTorus h) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

private lemma eq_iff (v u : ℝ × X) :
    projection h v = projection h u ↔ ∃ k : ℤ, shift h k u = v := by
  let := action h
  exact Quotient.eq''

private lemma cov : letI := action h; IsAddQuotientCoveringMap (projection h) ℤ := by
  let := action h
  refine { toIsQuotientMap := isQuotientMap_quotient_mk'
           continuous_const_vadd := fun k ↦ (shift h k).continuous
           apply_eq_iff_mem_orbit := Quotient.eq''
           disjoint := ?_ }
  intro z
  obtain ⟨W, hW, hd⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).disjoint z.1
  refine ⟨Prod.fst ⁻¹' W, continuous_fst.continuousAt hW, ?_⟩
  rintro k ⟨_, ⟨y, hy, rfl⟩, hz⟩
  let m : AddSubgroup.zmultiples (1 : ℝ) := ⟨(k : ℝ), ⟨k, by simp⟩⟩
  have hm : m = 0 := hd m ⟨(k : ℝ) + y.1, ⟨y.1, hy, rfl⟩, hz⟩
  exact_mod_cast (show (k : ℝ) = 0 from congrArg Subtype.val hm)

/-- **The integer cover of a mapping torus.**
The orbit projection from $\mathbb R\times X$ to the mapping torus of a homeomorphism $h$ is
a covering map. Two points project to the same point precisely when their times differ by an
integer $k$ and their second coordinates differ by the corresponding iterate $h^k$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the end identification, and §1.3,
Proposition 1.40(a), p. 72, for covering projections of covering actions. The integer cover
with these coordinates is derived here. -/
public theorem cyclic_cover : IsCoveringMap (projection h) ∧ ∀ a b : ℝ × X,
    projection h b = projection h a ↔ ∃ k : ℤ, b = ((k : ℝ) + a.1, (h ^ k) a.2) := by
  let := action h
  exact ⟨(cov h).isCoveringMap, fun a b ↦ (eq_iff h b a).trans (exists_congr fun _ ↦ eq_comm)⟩

private def cin : I × X → ℝ × X := Prod.map Subtype.val id

private lemma cin_closed : IsClosedEmbedding (cin (X := X)) :=
  isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id

/-- **Cylinder quotient map for a mapping torus.**
Restricting the orbit projection to $[0,1]\times X$ sends a pair $(t,x)$ to the orbit of
$(t,x)$ under integer time translation and the corresponding iterate of the homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the cylinder projection with the initial
end glued to the terminal end by the given map. -/
@[expose] public def cylinderMap : C(I × X, MappingTorus h) :=
  (projection h).comp ⟨Prod.map Subtype.val id, continuous_subtype_val.prodMap continuous_id⟩

private lemma strip_surj : Surjective (cylinderMap h) := by
  intro q
  obtain ⟨⟨t, x⟩, rfl⟩ := (cov h).surjective q
  let k := ⌊t⌋
  refine ⟨(⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (h ^ (-k)) x), ?_⟩
  apply Eq.symm
  apply (eq_iff h ..).mpr
  refine ⟨k, Prod.ext ?_ ?_⟩
  · change (k : ℝ) + Int.fract t = t
    rw [add_comm]
    exact Int.fract_add_floor t
  · change (h ^ k) ((h ^ (-k)) x) = x
    rw [← Homeomorph.mul_apply, ← zpow_add]; simp

private lemma strip_closed : IsClosedMap (cylinderMap h) := by
  intro s hs
  let := action h
  apply (cov h).toIsQuotientMap.isClosed_preimage.mp
  -- Saturation is a locally finite union of closed translates, even for a noncompact fibre.
  have he : projection h ⁻¹' (cylinderMap h '' s) = ⋃ k : ℤ, shift h k '' (cin '' s) := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, he⟩
      obtain ⟨k, hk⟩ := (eq_iff h z (cin u)).mp he.symm
      exact ⟨k, _, ⟨u, hu, rfl⟩, hk⟩
    · rintro ⟨k, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, ((eq_iff h ..).mpr ⟨k, rfl⟩).symm⟩
  rw [he]
  have lf : LocallyFinite (fun k : ℤ ↦ Icc (k : ℝ) ((k : ℝ) + 1)) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.mpr (tendsto_id (α := ℤ))))
  refine ((lf.preimage_continuous (g := fun p : ℝ × X ↦ p.1) continuous_fst).subset
    fun k ↦ ?_).isClosed_iUnion (fun k ↦ (shift h k).isClosedMap _ (cin_closed.isClosedMap _ hs))
  rintro y ⟨_, ⟨z, _, rfl⟩, rfl⟩
  exact ⟨le_add_of_nonneg_right z.1.2.1, add_le_add_right z.1.2.2 _⟩

private lemma strip_quot : IsQuotientMap (cylinderMap h) :=
  (strip_closed h).isQuotientMap (cylinderMap h).continuous (strip_surj h)

private lemma strip_eq (a b : I × X) : cylinderMap h b = cylinderMap h a ↔ b = a ∨
    (a.1 = 0 ∧ b.1 = 1 ∧ b.2 = h a.2) ∨ (b.1 = 0 ∧ a.1 = 1 ∧ a.2 = h b.2) := by
  rw [show cylinderMap h b = projection h (cin b) from rfl,
    show cylinderMap h a = projection h (cin a) from rfl, eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    have ht := congrArg Prod.fst hk
    have hx := congrArg Prod.snd hk
    change (k : ℝ) + (a.1 : ℝ) = (b.1 : ℝ) at ht
    change (h ^ k) a.2 = b.2 at hx
    have hl : (-1 : ℝ) ≤ k := by linarith [a.1.2.2, b.1.2.1]
    have hu : (k : ℝ) ≤ 1 := by linarith [a.1.2.1, b.1.2.2]
    have hl' : (-1 : ℤ) ≤ k := by exact_mod_cast hl
    have hu' : k ≤ 1 := by exact_mod_cast hu
    interval_cases k
    · right; right
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩
      · change (b.1 : ℝ) = 0
        push_cast at ht
        linarith [b.1.2.1, a.1.2.2]
      · change (a.1 : ℝ) = 1
        push_cast at ht
        linarith [b.1.2.1, a.1.2.2]
      · simp [← hx]
    · exact Or.inl (Prod.ext (Subtype.ext (by simpa using ht.symm)) (by simpa using hx.symm))
    · right; left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, by simpa using hx.symm⟩
      · change (a.1 : ℝ) = 0
        push_cast at ht
        linarith [a.1.2.1, b.1.2.2]
      · change (b.1 : ℝ) = 1
        push_cast at ht
        linarith [a.1.2.1, b.1.2.2]
  · rintro (rfl | ⟨ha, hb, hx⟩ | ⟨hb, ha, hx⟩)
    · exact ⟨0, by apply Prod.ext <;> simp [shift, cin]⟩
    · exact ⟨1, by apply Prod.ext <;> simp [shift, cin, ha, hb, hx]⟩
    · exact ⟨-1, by apply Prod.ext <;> simp [shift, cin, ha, hb, hx]⟩

/-- **The closed cylinder presents the mapping torus.**
The map from $[0,1]\times X$ to the mapping torus of a homeomorphism $h$ is a quotient map.
Two representatives agree in the quotient precisely when they coincide or one is $(0,x)$ and
the other is $(1,h(x))$. There are no further identifications in the interior or at an end.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the defining quotient by the seam.
The comparison with the integer cover and the precise equality criterion for a homeomorphism
are derived here. -/
public theorem cylinder_presentation : IsQuotientMap (cylinderMap h) ∧ ∀ a b : I × X,
    cylinderMap h b = cylinderMap h a ↔ b = a ∨ (a.1 = 0 ∧ b.1 = 1 ∧ b.2 = h a.2) ∨
      (b.1 = 0 ∧ a.1 = 1 ∧ a.2 = h b.2) := ⟨strip_quot h, strip_eq h⟩

private def period (t : ℝ) : AddCircle (1 : ℝ) := t

private lemma period_eq {u v : ℝ} : period v = period u ↔ ∃ k : ℤ, (k : ℝ) + u = v := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp he.symm
    refine ⟨k, ?_⟩
    change k • (1 : ℝ) = -u + v at hk
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  · rintro ⟨k, rfl⟩
    apply Eq.symm
    apply QuotientAddGroup.eq.mpr
    exact ⟨k, by simp [zsmul_eq_mul]⟩

private def phaseFun : MappingTorus h → AddCircle (1 : ℝ) := by
  let := action h
  exact Quotient.lift (fun v : ℝ × X ↦ period v.1) (fun v u he ↦ by
    obtain ⟨k, rfl⟩ := he
    exact period_eq.mpr ⟨k, rfl⟩)

/-- **Time projection of a mapping torus onto the circle.**
The point represented by $(t,x)$ maps continuously to the class of $t$ in
$\mathbb R/\mathbb Z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=386),
online edition, §4.2, Example 4.43, p. 377, for the base projection of the interval
reflection bundle; §2.2, Example 2.48, p. 151, for the mapping torus. The general
homeomorphism case is derived here. -/
public def phase : C(MappingTorus h, AddCircle (1 : ℝ)) := ⟨phaseFun h, by
  let := action h
  apply (cov h).toIsQuotientMap.continuous_iff.mpr
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst⟩

private abbrev J (r : ℝ) := Ioo (r - 1 / 2) (r + 1 / 2)

private abbrev localTime (r : ℝ) (t : J r) := period t.val

/-- **A time arc for a mapping-torus chart.**
For a real time $r$, take in $\mathbb R/\mathbb Z$ the image of $(r-1/2,r+1/2)$ under
reduction modulo one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=386),
online edition, §4.2, p. 377, for local product charts and Example 4.43 for a circle
base. The specific time arcs are chosen here. -/
@[expose] public def arc (r : ℝ) : Set (AddCircle (1 : ℝ)) :=
  range (fun t : Ioo (r - 1 / 2) (r + 1 / 2) ↦ (t.val : AddCircle (1 : ℝ)))

private lemma localInj (r : ℝ) : Injective (localTime r) := by
  intro a b hab
  have hm (t : J r) : t.val ∈ Ico (r - 1 / 2) (r - 1 / 2+1) := ⟨t.2.1.le, by linarith [t.2.2]⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hm a) (hm b)).mp hab)

private lemma localEmb (r : ℝ) : IsOpenEmbedding (localTime r) := by
  let hp := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph
  exact .of_continuous_injective_isOpenMap (hp.continuous.comp continuous_subtype_val) (localInj r)
    (hp.isOpenMap.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap)

/-- **The time arcs cover the circle.**
The image modulo one of each interval $(r-1/2,r+1/2)$ is open, and these images together
cover the circle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=386),
online edition, §4.2, p. 377, for the local chart condition on a bundle. This cover by
explicit time arcs is derived here. -/
public theorem open_arcs : (∀ r, IsOpen (arc r)) ∧ ⋃ r : ℝ, arc r = univ := by
  refine ⟨fun r ↦ (localEmb r).isOpen_range, eq_univ_of_forall fun c ↦ ?_⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) c
  exact mem_iUnion.mpr ⟨s, ⟨s, by constructor <;> linarith⟩, rfl⟩

private def ins (r : ℝ) (p : J r × X) := projection h (p.1.val, p.2)

private lemma insEmb (r : ℝ) : IsOpenEmbedding (ins h r) := by
  let := action h
  let i : J r × X → ℝ × X := Prod.map Subtype.val id
  have ei : IsOpenEmbedding i := isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  refine .of_continuous_injective_isOpenMap ((projection h).continuous.comp ei.continuous) ?_
    ((cov h).isCoveringMap.isOpenMap.comp ei.isOpenMap)
  intro a b he
  have htime : a.1 = b.1 := localInj r (congrArg (phase h) he)
  obtain ⟨k, hk⟩ := (eq_iff h ..).mp he
  have ht := congrArg Prod.fst hk
  change (k : ℝ) + (b.1 : ℝ)=(a.1 : ℝ) at ht
  rw [htime] at ht
  have h0 : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
  have hx := congrArg Prod.snd hk
  change (h ^ k) b.2=a.2 at hx
  exact Prod.ext htime (by simpa [h0] using hx.symm)

private lemma ins_range (r : ℝ) : range (ins h r) = (phase h) ⁻¹' arc r := by
  ext q
  constructor
  · rintro ⟨⟨t, x⟩, rfl⟩; exact ⟨t, rfl⟩
  · intro hq
    obtain ⟨⟨s, x⟩, rfl⟩ := (cov h).surjective q
    obtain ⟨t, ht⟩ := hq
    obtain ⟨k, hk⟩ := (period_eq (v := t.val) (u := s)).mp ht
    exact ⟨(t, (h ^ k) x), (eq_iff h ..).mpr ⟨k, Prod.ext hk rfl⟩⟩

/-- **Product charts for the mapping-torus projection.**
Over the arc obtained from $(r-1/2,r+1/2)$ modulo one, the mapping torus of $h:X\to X$ is
homeomorphic to the product of that arc with $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=386),
online edition, §4.2, Example 4.43, p. 377, for the interval reflection bundle and the
preceding definition of local trivializations; §2.2, Example 2.48, p. 151, for the mapping
torus. These product charts for any homeomorphism are derived here. -/
public def chart (r : ℝ) : arc r × X ≃ₜ (phase h ⁻¹' arc r) :=
  (((localEmb r).isEmbedding.toHomeomorph.symm.prodCongr (Homeomorph.refl X)).trans
    (insEmb h r).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr (ins_range h r))

private lemma chart_time (r : ℝ) (c : arc r) (x : X) : phase h (chart h r (c, x)).val = c.val := by
  exact congrArg Subtype.val ((localEmb r).isEmbedding.toHomeomorph.apply_symm_apply c)

private lemma chart_on (r : ℝ) (s : J r) (x : X) :
    (chart h r (⟨localTime r s, ⟨s, rfl⟩⟩, x)).val = projection h (s.val, x) := by
  let e := (localEmb r).isEmbedding.toHomeomorph
  change ins h r (e.symm (e s), x) = _
  rw [Homeomorph.symm_apply_apply]; rfl

/-- **Time and fibre coordinates in a mapping-torus chart.**
The chart over a time arc commutes with projection to the base circle. If $s$ is the real
representative of a point in the interval $(r-1/2,r+1/2)$, the chart sends its class together
with $x$ to the orbit of $(s,x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=386),
online edition, §4.2, p. 377, for the projection property of local trivializations and
Example 4.43 for the interval reflection case. The explicit lift-coordinate formula for an
arbitrary mapping torus of a homeomorphism is derived here. -/
public theorem chart_coordinates (r : ℝ) :
    (∀ (c : arc r) (x : X), phase h (chart h r (c, x)).val = c.val) ∧
    ∀ (s : Ioo (r - 1 / 2) (r + 1 / 2)) (x : X),
      (chart h r (⟨(s.val : AddCircle (1 : ℝ)), ⟨s, rfl⟩⟩, x)).val = projection h (s.val, x) :=
  ⟨chart_time h r, chart_on h r⟩

/-- **Positive time around the circle returns by the inverse gluing map.**
In the convention $(0,x)\sim(1,h(x))$, the path $s\mapsto[s,x]$ with constant fibre
coordinate projects to one positive circuit of the circle. Its initial and final points,
expressed at time zero, are $[0,x]$ and $[0,h^{-1}(x)]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=160),
online edition, §2.2, Example 2.48, p. 151, for the direction of the seam identification.
The return formula for the constant-coordinate path is derived here. -/
public theorem positive_return (x : X) :
    let γ : C(I, MappingTorus h) := (cylinderMap h).comp ⟨fun s ↦ (s, x), by fun_prop⟩
    (∀ s, phase h (γ s) = ((s : ℝ) : AddCircle (1 : ℝ))) ∧
      γ 0 = projection h (0, x) ∧ γ 1 = projection h (0, h.symm x) := by
  refine ⟨fun _ ↦ rfl, rfl, (eq_iff h ..).mpr ⟨1, ?_⟩⟩
  apply Prod.ext <;> simp [shift]

end Topology.MappingTorus

end
