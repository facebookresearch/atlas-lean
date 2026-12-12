/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Phase charts for the complex projective circle bundle

We use the existing attachment projection from the unit sphere to the space of lines.
For a nonzero linear coordinate, rotating its phase to one picks a preferred unit vector
on each line in its affine open set. Continuity of this choice is only asserted on that set.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author’s online edition, §4.2, Example 4.44, printed p. 377.
-/

public noncomputable section

open Set Metric Function Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization.HopfCircle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
local notation "S" => sphere (0 : V) 1
local notation "π" => CellAttachment.attaching V

/- Circle multiplication on the unit sphere in a complex normed space. -/
@[expose] def rotate (a : Circle) (u : S) : S :=
  ⟨(a : ℂ) • u.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Circle.norm_coe,
    norm_eq_of_mem_sphere u, one_mul])⟩

@[simp] lemma rotate_one (u : S) : rotate 1 u = u := by
  apply Subtype.ext; change (1 : ℂ) • u.val = u.val; rw [one_smul]

lemma rotate_mul (a b : Circle) (u : S) : rotate (a * b) u = rotate a (rotate b u) :=
  Subtype.ext (mul_smul _ _ _)

@[fun_prop] lemma continuous_rotate : Continuous (fun z : Circle × S => rotate z.1 z.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp
    continuous_snd)).subtype_mk _

@[simp] lemma attaching_rotate (a : Circle) (u : S) : π (rotate a u) = π u :=
  (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a, rfl⟩

/-- **Two unit vectors represent the same complex line precisely up to a unique circle scalar.**
In a complex normed space, two unit vectors have the same image in projective space
if and only if exactly one unit complex scalar rotates the first to the second.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377, for finite complex projective spaces.
The version for a complex normed space of arbitrary dimension is derived here. -/
theorem attaching_eq_iff (u v : S) : π u = π v ↔ ∃! a : Circle, rotate a u = v := by
  constructor
  · intro h; obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp h.symm
    have normc := congrArg norm hc
    rw [norm_smul, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one] at normc
    refine ⟨⟨c, mem_sphere_zero_iff_norm.mpr normc⟩, Subtype.ext hc, fun b hb => ?_⟩
    exact Circle.ext (smul_left_injective ℂ (ne_zero_of_mem_unit_sphere u)
      ((congrArg Subtype.val hb).trans hc.symm))
  · rintro ⟨a, rfl, _⟩; simp

/-- **The projection from the unit sphere to complex projective space is an open quotient.**
Passing from all nonzero vectors to vectors of norm one leaves the projective quotient
topology unchanged; in fact the image of every open subset of the unit sphere is open.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377, for the finite-dimensional circle
quotient. The open quotient in arbitrary complex normed dimension is derived here. -/
theorem isOpenQuotientMap_attaching : IsOpenQuotientMap π := by
  let n : C({v : V // v ≠ 0}, S) := ⟨fun v => ⟨(‖v.val‖ : ℂ)⁻¹ • v.val,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm v.2)⟩, by
      apply Continuous.subtype_mk; exact ((Complex.continuous_ofReal.comp
        continuous_subtype_val.norm).inv₀ (fun v => by simp [v.2])).smul continuous_subtype_val⟩
  have surj : Surjective n := fun u => ⟨⟨u.val, ne_zero_of_mem_unit_sphere u⟩, Subtype.ext (by
    change (‖u.val‖ : ℂ)⁻¹ • u.val = u.val; simp [norm_eq_of_mem_sphere u])⟩
  apply IsOpenQuotientMap.of_comp n.continuous surj (CellAttachment.attaching V).continuous
  have e : π ∘ n = mk' ℂ := funext fun v => (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_, rfl⟩
  rw [e]; exact isOpenQuotientMap_mk'

open Classical in
private def phase (z : ℂ) : Circle := if h : z = 0 then 1 else
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

private lemma coe_phase {z : ℂ} (hz : z ≠ 0) : ↑(phase z) = z / (‖z‖ : ℂ) := by simp [phase, hz]

private lemma continuousAt_phase {z : ℂ} (hz : z ≠ 0) : ContinuousAt phase z := by
  apply (Topology.IsInducing.subtypeVal (t := sphere (0 : ℂ) 1)).continuousAt_iff.mpr
  apply (continuous_id.continuousAt.div
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hz)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz] with x hx
  exact coe_phase hx

private lemma phase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z * w) = phase z * phase w := by
  apply Circle.ext; rw [coe_phase (mul_ne_zero hz hw), Circle.coe_mul, coe_phase hz, coe_phase hw,
    norm_mul, Complex.ofReal_mul]; ring

private lemma phase_rotate (a : Circle) {z : ℂ} (hz : z ≠ 0) :
    phase ((a : ℂ) * z) = a * phase z := by
  rw [phase_mul a.coe_ne_zero hz]; congr 1; apply Circle.ext; simp [coe_phase a.coe_ne_zero]

private def pick (p : ℙ ℂ V) : S := (exists_mk_sphere_eq p).choose
private lemma pick_spec (p : ℙ ℂ V) : π (pick p) = p := (exists_mk_sphere_eq p).choose_spec

variable (f g : V →L[ℂ] ℂ)

-- Outside the affine open the chosen value is immaterial; continuity is required only inside.
private def frame (p : ℙ ℂ V) : S := rotate (phase (f (pick p).val))⁻¹ (pick p)

private lemma frame_proj (p : ℙ ℂ V) : π (frame f p) = p :=
  (attaching_rotate ..).trans (pick_spec p)

private lemma frame_on_unit (u : S) (h : f u.val ≠ 0) :
    frame f (π u) = rotate (phase (f u.val))⁻¹ u := by
  obtain ⟨a, ha, _⟩ := (attaching_eq_iff u (pick (π u))).mp (pick_spec _).symm
  unfold frame; rw [← ha]; change rotate (phase (f ((a : ℂ) • u.val)))⁻¹ (rotate a u) = _
  rw [map_smul, smul_eq_mul, phase_rotate a h, ← rotate_mul]; simp

private lemma continuousOn_frame : ContinuousOn (frame f) (affineOpen f) := by
  refine (isOpen_affineOpen f).continuousOn_iff.mpr fun p hp => ?_
  obtain ⟨u, rfl⟩ := (isOpenQuotientMap_attaching (V := V)).surjective p
  have hf : f u.val ≠ 0 := (mk_mem_affineOpen f _ _).mp hp
  rw [← (isOpenQuotientMap_attaching (V := V)).continuousAt_comp_iff (x := u)]
  have h : ContinuousAt (fun w : S => phase (f w.val)) u :=
    (continuousAt_phase hf).comp (f := fun w : S => f w.val)
      (f.continuous.comp continuous_subtype_val).continuousAt
  apply (continuous_rotate.continuousAt.comp (h.inv.prodMk (continuousAt_id))).congr_of_eventuallyEq
  have nb := (isOpen_ne_fun (f.continuous.comp continuous_subtype_val) continuous_const).mem_nhds hf
  filter_upwards [nb] with w hw using frame_on_unit f w hw

private lemma phase_frame {p : ℙ ℂ V} (hp : p ∈ affineOpen f) :
    f (frame f p).val ≠ 0 ∧ phase (f (frame f p).val) = 1 := by
  let u := pick p
  have hu : f u.val ≠ 0 := (mk_mem_affineOpen f _ _).mp ((pick_spec p).symm ▸ hp)
  change f ((↑(phase (f u.val))⁻¹ : ℂ) • u.val) ≠ 0 ∧
    phase (f ((↑(phase (f u.val))⁻¹ : ℂ) • u.val)) = 1
  rw [map_smul, smul_eq_mul, phase_rotate _ hu, inv_mul_cancel]
  exact ⟨mul_ne_zero (Circle.coe_ne_zero _) hu, rfl⟩

private def encode : C(π ⁻¹' affineOpen f, affineOpen f × Circle) where
  toFun u := (⟨π u.val, u.2⟩, phase (f u.val.val))
  continuous_toFun :=
    ((CellAttachment.attaching V).continuous.comp continuous_subtype_val).subtype_mk _
    |>.prodMk (continuous_iff_continuousAt.mpr fun u =>
      (continuousAt_phase ((mk_mem_affineOpen f _ _).mp u.2)).comp
        (f := fun w : π ⁻¹' affineOpen f => f w.val.val)
        (f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt)

private def decode : C(affineOpen f × Circle, π ⁻¹' affineOpen f) where
  toFun z := ⟨rotate z.2 (frame f z.1),
    (congrArg (· ∈ affineOpen f) ((attaching_rotate z.2 (frame f z.1)).trans
      (frame_proj f z.1))).mpr z.1.2⟩
  continuous_toFun := (continuous_rotate.comp (continuous_snd.prodMk
    ((continuousOn_frame f).domRestrict.comp continuous_fst))).subtype_mk _

private lemma decode_encode (u : π ⁻¹' affineOpen f) : decode f (encode f u) = u := by
  apply Subtype.ext; change rotate (phase _) (frame f (π u.val)) = u.val
  rw [frame_on_unit f _ ((mk_mem_affineOpen f _ _).mp u.2), ← rotate_mul]; simp

private lemma encode_decode (z : affineOpen f × Circle) : encode f (decode f z) = z := by
  apply Prod.ext
  · apply Subtype.ext; exact (attaching_rotate ..).trans (frame_proj f z.1)
  · change phase (f ((z.2 : ℂ) • (frame f z.1).val)) = z.2
    rw [map_smul, smul_eq_mul, phase_rotate _ (phase_frame f z.1.2).1, (phase_frame f z.1.2).2,
      mul_one]

/-- **A nonvanishing coordinate trivializes the complex projective circle bundle by its phase.**
Over the affine open of a continuous linear functional, a unit vector is sent to its line
and the phase of the functional on that vector. Inverting the chart rotates the chosen
unit representative of positive coordinate by the specified circle scalar.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377, for coordinate trivializations of
finite complex projective spaces. The charts for arbitrary functionals and normed spaces
are derived here. -/
def chart : (π ⁻¹' affineOpen f) ≃ₜ affineOpen f × Circle where
  toFun := encode f
  invFun := decode f
  left_inv := decode_encode f
  right_inv := encode_decode f
  continuous_toFun := (encode f).continuous
  continuous_invFun := (decode f).continuous

@[simp] lemma chart_fst (u : π ⁻¹' affineOpen f) : ((chart f u).1 : ℙ ℂ V) = π u.val := by rfl

theorem chart_coordinate (u : π ⁻¹' affineOpen f) :
    ((chart f u).2 : ℂ) = f u.val.val / (‖f u.val.val‖ : ℂ) :=
  coe_phase ((mk_mem_affineOpen f _ _).mp u.2)

/- The total functions use junk values outside the affine open, as in any trivialization. -/
def trivialization : Bundle.Trivialization Circle π where
  toFun u := (π u, phase (f u.val))
  invFun z := rotate z.2 (frame f z.1)
  source := π ⁻¹' affineOpen f
  target := affineOpen f ×ˢ univ
  map_source' := fun {_} h => ⟨h, trivial⟩
  map_target' := fun {z} hz => (congrArg (· ∈ affineOpen f)
    ((attaching_rotate z.2 (frame f z.1)).trans (frame_proj f z.1))).mpr hz.1
  left_inv' := fun {u} h => congrArg Subtype.val (decode_encode f ⟨u, h⟩)
  right_inv' := fun {z} h => congrArg (fun w : affineOpen f × Circle => (w.1.val, w.2))
    (encode_decode f (⟨z.1, h.1⟩, z.2))
  open_source := (isOpen_affineOpen f).preimage (CellAttachment.attaching V).continuous
  open_target := (isOpen_affineOpen f).prod isOpen_univ
  continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.prodMap continuous_id).comp (encode f).continuous)
  continuousOn_invFun := continuous_rotate.comp_continuousOn (continuous_snd.continuousOn.prodMk
    ((continuousOn_frame f).comp continuous_fst.continuousOn
      (fun (z : ℙ ℂ V × Circle) (hz : z ∈ affineOpen f ×ˢ univ) => hz.1)))
  baseSet := affineOpen f
  open_baseSet := isOpen_affineOpen f
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp] lemma baseSet_trivialization : (trivialization f).baseSet = affineOpen f := by rfl

theorem trivialization_coordinate (u : S) (hu : π u ∈ affineOpen f) :
    (((trivialization f) u).2 : ℂ) = f u.val / (‖f u.val‖ : ℂ) := chart_coordinate f ⟨u, hu⟩

/-- **The projective unit-sphere projection is locally a principal circle bundle.**
Every line in a complex normed space belongs to a functional chart. There the projection is the
first coordinate and scalar rotation acts by circle multiplication in the second coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377, for finite-dimensional coordinate
charts. The equivariant formulation for any complex normed space is derived here. -/
theorem locally_principal (p : ℙ ℂ V) : ∃ t : Bundle.Trivialization Circle π, p ∈ t.baseSet ∧
    ∀ (a : Circle) (u : S), π u ∈ t.baseSet → t (rotate a u) = (π u, a * (t u).2) := by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℂ) p.rep_ne_zero
  refine ⟨trivialization f, hf, fun a u hu => Prod.ext (attaching_rotate a u) ?_⟩
  change phase (f ((a : ℂ) • u.val)) = a * phase (f u.val)
  rw [map_smul, smul_eq_mul, phase_rotate a ((mk_mem_affineOpen f _ _).mp hu)]

/-- **The transition function of two projective circle charts is the phase of their ratio.**
Where both complex linear functionals are nonzero on the line, changing from the first
chart to the second multiplies the fiber coordinate by the phase of their ratio: the
second functional divided by the first.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377, for the phase coordinates. The
transition formula for arbitrary functional charts is derived here. -/
def transition (p : ℙ ℂ V) : Circle := phase (ratio f g p)

private lemma transition_mul (u : S) (hf : π u ∈ affineOpen f) (hg : π u ∈ affineOpen g) :
    transition f g (π u) * phase (f u.val) = phase (g u.val) := by
  have h := (mk_mem_affineOpen f _ _).mp hf
  have k := (mk_mem_affineOpen g _ _).mp hg
  change phase (ratio f g (mk ℂ u.val _)) * phase (f u.val) = _
  rw [ratio_mk, ← phase_mul (div_ne_zero k h) h, div_mul_cancel₀ _ h]

theorem transition_formula {p : ℙ ℂ V} (hf : p ∈ affineOpen f) (hg : p ∈ affineOpen g) :
    (transition f g p : ℂ) = ratio f g p / (‖ratio f g p‖ : ℂ) :=
  coe_phase (div_ne_zero hg hf)

theorem coordChange_eq {p : ℙ ℂ V} (hf : p ∈ affineOpen f) (hg : p ∈ affineOpen g) (a : Circle) :
    (trivialization f).coordChange (trivialization g) p a = transition f g p * a := by
  let u := frame f p
  have proj : π u = p := frame_proj f p
  have gg : g u.val ≠ 0 := (mk_mem_affineOpen g _ _).mp ((congrArg (· ∈ affineOpen g) proj).mpr hg)
  have e := transition_mul f g u ((congrArg (· ∈ affineOpen f) proj).mpr hf)
    ((congrArg (· ∈ affineOpen g) proj).mpr hg)
  rw [proj, show phase (f u.val) = 1 from (phase_frame f hf).2, mul_one] at e
  change phase (g ((a : ℂ) • u.val)) = _
  rw [map_smul, smul_eq_mul, phase_rotate a gg, ← e, mul_comm]

/-- **Projective phase transitions form a continuous circle cocycle.**
Transition functions are continuous on the double overlaps. On every triple overlap
the changes from first to second and from second to third compose to the direct change.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.44, p. 377. This continuous cocycle for
functional charts is derived here from the coordinate formula. -/
theorem transition_cocycle (h : V →L[ℂ] ℂ) :
    ContinuousOn (transition f g) (affineOpen f ∩ affineOpen g) ∧
    ∀ p ∈ affineOpen f ∩ affineOpen g ∩ affineOpen h,
      transition g h p * transition f g p = transition f h p := by
  constructor
  · intro p hp
    have nz : ratio f g p ≠ 0 := div_ne_zero hp.2 hp.1
    exact (continuousAt_phase nz).comp_continuousWithinAt (f := ratio f g)
      ((continuousOn_ratio f g p hp.1).mono inter_subset_left)
  · intro p hp; obtain ⟨u, rfl⟩ := (isOpenQuotientMap_attaching (V := V)).surjective p
    apply mul_right_cancel (b := phase (f u.val))
    rw [mul_assoc, transition_mul f g u hp.1.1 hp.1.2, transition_mul g h u hp.1.2 hp.2,
      transition_mul f h u hp.1.1 hp.2]

end Projectivization.HopfCircle
