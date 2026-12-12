/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous winding numbers on the shrinking wedge of circles

The coordinate axes of a countable product of circles carry the subspace topology, not
an infinite coproduct topology. We identify their union with tangent circles in the plane
and realize arbitrary integer winding sequences by single based loops.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Example 1.25, printed p. 49, and §1.3, p. 63.
-/

public noncomputable section
open Set Filter Topology Function Metric
open scoped unitInterval OnePoint
namespace HawaiianEarring

local notation "T" => AddCircle (1 : ℝ)

/-- **The coordinate model of the shrinking wedge of circles.** In the countable product
of $\mathbb R/\mathbb Z$ take the families having at most one nonzero coordinate, with
the subspace topology. All the coordinate circles meet at the zero family.

Source: This coordinate model is derived here for the planar space in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 1.25, p. 49. -/
abbrev Axes := {v : ℕ → AddCircle (1 : ℝ) // ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j}

-- The common zero of all the axes.
def origin : Axes := ⟨0, by simp⟩

/-- **Inclusion of one circle in the shrinking wedge.** In the coordinate model of the
Hawaiian earring, insert a circle parameter in coordinate $n$ and put zero in every
other coordinate. The zero parameter gives the common origin.

Source: This parametrization is defined here for the individual circles of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 1.25, p. 49. -/
@[expose] def axis (n : ℕ) : C(T, Axes) := ⟨fun a ↦ ⟨fun j ↦ if j = n then a else 0, by
  intro i j hi hj; by_contra e; by_cases h : i = n
  · subst i; exact hj (ite_eq_right (Ne.symm e))
  · exact hi (ite_eq_right h)⟩, by
    apply Continuous.subtype_mk; apply continuous_pi; intro j
    by_cases h : j = n
    · simpa only [ite_eq_left h, Function.id_def] using (continuous_id : Continuous (id : T → T))
    · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : T ↦ (0 : T)))⟩

@[simp] theorem axis_zero (n : ℕ) : axis n 0 = origin := by
  apply Subtype.ext; funext j; simp [axis, origin]

private def layer (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma layer_pos (n : ℕ) : 0 < layer n := by unfold layer; positivity
private lemma layer_inj : Injective layer := by
  intro n m h; simpa [layer] using h

/-- **The planar shrinking wedge.** In the complex plane the circle with index $n\ge0$
has real center $1/(n+1)$ and radius $1/(n+1)$. The Hawaiian earring is their union
with the topology induced by the Euclidean plane; the common basepoint is zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49, with the circles indexed here from zero. -/
abbrev Plane := ↥(⋃ n : ℕ, sphere ((1 / (n + 1 : ℝ) : ℝ) : ℂ) (1 / (n + 1 : ℝ)))

private abbrev angle := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
private lemma angle_zero : angle 0 = 1 := by simp [angle, AddCircle.homeomorphCircle_apply]
private def rad : C(OnePoint ℕ, ℝ) := OnePoint.continuousMapMkNat layer 0
  tendsto_one_div_add_atTop_nhds_zero_nat

-- A compact parameter space for both models, with every phase at infinity sent to zero.
private abbrev K := OnePoint ℕ × T
private def draw : C(K, ℂ) := ⟨fun z ↦ (rad z.1 : ℂ) * (1 - (angle z.2 : ℂ)), by
  apply Continuous.mul (Complex.continuous_ofReal.comp (rad.continuous.comp continuous_fst))
  have hv : Continuous (fun x : Circle ↦ (x : ℂ)) := continuous_subtype_val
  exact continuous_const.sub (hv.comp (angle.continuous.comp continuous_snd))⟩
private lemma draw_some (n : ℕ) (a : T) : draw (n, a) = (layer n : ℂ) * (1 - (angle a : ℂ)) := rfl
private lemma draw_inf (a : T) : draw (∞, a) = 0 := by change (0 : ℂ) * _ = 0; simp
private lemma draw_zero (n : ℕ) : draw (n, 0) = 0 := by rw [draw_some, angle_zero]; simp
private lemma same_circle (n : ℕ) (a : T) : draw (n, a) ∈ sphere (layer n : ℂ) (layer n) := by
  rw [mem_sphere, dist_eq_norm, draw_some, show (layer n : ℂ) * (1 - (angle a : ℂ)) - layer n =
    -(layer n : ℂ) * (angle a : ℂ) by ring, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (layer_pos _), Circle.norm_coe, mul_one]
private lemma draw_injective (n : ℕ) : Injective (fun a : T ↦ draw (n, a)) := by
  intro a b h; apply angle.injective; apply Subtype.ext
  change draw (n, a) = draw (n, b) at h
  rw [draw_some, draw_some] at h
  have h' := mul_left_cancel₀ (show (layer n : ℂ) ≠ 0 by exact_mod_cast (layer_pos n).ne') h
  exact sub_right_injective h'
private lemma circles_meet {n m : ℕ} {w : ℂ} (hn : w ∈ sphere (layer n : ℂ) (layer n))
    (hm : w ∈ sphere (layer m : ℂ) (layer m)) (h : n ≠ m) : w = 0 := by
  have eq (r : ℝ) (hr : w ∈ sphere (r : ℂ) r) : w.re ^ 2 + w.im ^ 2 = 2 * r * w.re := by
    rw [mem_sphere, dist_eq_norm] at hr
    have e := congrArg (fun x : ℝ ↦ x ^ 2) hr
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero] at e
    nlinarith
  have e := eq _ hn; have f := eq _ hm
  have z : (layer n - layer m) * w.re = 0 := by linarith
  have re := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (layer_inj.ne h))
  rw [re] at e; norm_num at e; exact Complex.ext re (by simpa using e)

private def address : C(K, Axes) := ⟨fun z ↦ z.1.elim origin (fun n ↦ axis n z.2), by
  classical
  apply Continuous.subtype_mk; apply continuous_pi; intro j
  have hcl : IsClopen ({(j : OnePoint ℕ)} : Set (OnePoint ℕ)) := ⟨isClosed_singleton, by
    simpa using OnePoint.isOpenMap_coe ({j} : Set ℕ) (isOpen_discrete _)⟩
  have exactAt : (fun z : K ↦ (z.1.elim origin (fun n ↦ axis n z.2)).val j) =
      fun z ↦ if z.1 ∈ ({(j : OnePoint ℕ)} : Set (OnePoint ℕ)) then z.2 else 0 := by
    funext ⟨i, a⟩; induction i using OnePoint.rec with
    | infty => simp [origin]
    | coe n => by_cases h : j = n <;> simp [axis, h, eq_comm]
  change Continuous (fun z : K ↦ (z.1.elim origin (fun n ↦ axis n z.2)).val j)
  rw [exactAt]; exact continuous_if (fun z hz ↦ by
    exfalso; change z ∈ frontier (Prod.fst ⁻¹' {(j : OnePoint ℕ)} : Set K) at hz
    rw [(hcl.preimage continuous_fst).frontier_eq] at hz; exact hz)
    continuous_snd.continuousOn continuous_const.continuousOn⟩
private lemma address_surj : Surjective address := by
  intro v; by_cases h : ∀ j, v.val j = 0
  · exact ⟨(∞, 0), Subtype.ext (funext fun i ↦ (h i).symm)⟩
  · push Not at h; obtain ⟨n, hn⟩ := h; refine ⟨(n, v.val n), Subtype.ext (funext fun j ↦ ?_)⟩
    change (if j = n then v.val n else 0) = v.val j
    by_cases e : j = n
    · subst j; simp
    · rw [ite_eq_right e]; by_contra H; exact e ((v.2 j n (Ne.symm H) hn))

-- A quotient of the compact parameter space by its coordinate-address fibers.
private lemma draw_factors : FactorsThrough draw address := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  induction i using OnePoint.rec with
  | infty =>
    induction j using OnePoint.rec with
    | infty => rw [draw_inf, draw_inf]
    | coe m =>
      have e := congrArg (fun z : Axes ↦ z.val m) h
      change 0 = (if m = m then b else 0) at e
      simp only [ite_true] at e
      rw [← e, draw_zero, draw_inf]
  | coe n =>
    induction j using OnePoint.rec with
    | infty =>
      have e := congrArg (fun z : Axes ↦ z.val n) h
      change (if n = n then a else 0) = 0 at e
      simp only [ite_true] at e
      rw [e, draw_zero, draw_inf]
    | coe m =>
      have e (k : ℕ) := congrArg (fun z : Axes ↦ z.val k) h
      change ∀ k, (if k = n then a else 0) = (if k = m then b else 0) at e
      by_cases eq : n = m
      · subst m; have z := e n; simp only [ite_true] at z; rw [z]
      · have A := e n; have B := e m
        simp only [ite_true, ite_eq_right eq] at A
        simp only [ite_true, ite_eq_right (Ne.symm eq)] at B
        rw [A, ← B, draw_zero, draw_zero]

private lemma draw_onto_circle (n : ℕ) {w : ℂ} (hw : w ∈ sphere (layer n : ℂ) (layer n)) :
    ∃ a : T, draw (n, a) = w := by
  have hn : (layer n : ℂ) ≠ 0 := by exact_mod_cast (layer_pos n).ne'
  let z : Circle := ⟨((layer n : ℂ) - w) / layer n, by
    change ((layer n : ℂ) - w) / layer n ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, ← dist_eq_norm, dist_comm, mem_sphere.mp hw,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (layer_pos _), div_self (layer_pos _).ne']⟩
  refine ⟨angle.symm z, ?_⟩; rw [draw_some, angle.apply_symm_apply]
  change _ * (1 - (_ - _) / _) = _
  field_simp; ring

private lemma draw_mem (z : K) : draw z ∈ (⋃ n, sphere (layer n : ℂ) (layer n)) := by
  obtain ⟨i, a⟩ := z; induction i using OnePoint.rec with
  | infty => rw [draw_inf, ← draw_zero 0]; exact mem_iUnion.mpr ⟨0, same_circle ..⟩
  | coe n => exact mem_iUnion.mpr ⟨n, same_circle ..⟩

private def onPlane : C(Axes, ℂ) := (IsQuotientMap.of_surjective_continuous address_surj
  address.continuous).lift draw draw_factors
private lemma onPlane_axis (n : ℕ) (a : T) : onPlane (axis n a) = draw (n, a) :=
  DFunLike.congr_fun ((IsQuotientMap.of_surjective_continuous address_surj
    address.continuous).lift_comp draw draw_factors) ((n : OnePoint ℕ), a)
private lemma axes_cases (v : Axes) : ∃ n a, v = axis n a := by
  obtain ⟨⟨i, a⟩, rfl⟩ := address_surj v; induction i using OnePoint.rec with
  | infty => exact ⟨0, 0, (axis_zero 0).symm⟩
  | coe n => exact ⟨n, a, rfl⟩

private lemma onPlane_mem (v : Axes) : onPlane v ∈ (⋃ n, sphere (layer n : ℂ) (layer n)) := by
  obtain ⟨n, a, rfl⟩ := axes_cases v; rw [onPlane_axis]; exact draw_mem _
private def toPlane : C(Axes, Plane) := ⟨fun v ↦ ⟨onPlane v, onPlane_mem v⟩,
  onPlane.continuous.subtype_mk onPlane_mem⟩

private lemma toPlane_bijective : Bijective toPlane := by
  constructor
  · intro v w e; obtain ⟨n, a, rfl⟩ := axes_cases v; obtain ⟨m, b, rfl⟩ := axes_cases w
    have h := congrArg Subtype.val e; change onPlane (axis n a) = onPlane (axis m b) at h
    rw [onPlane_axis, onPlane_axis] at h
    by_cases eq : n = m
    · subst m; rw [draw_injective n h]
    · have z := circles_meet (same_circle n a) (h ▸ same_circle m b) eq
      rw [draw_injective n (z.trans (draw_zero n).symm),
        draw_injective m (h.symm.trans (z.trans (draw_zero m).symm)), axis_zero, axis_zero]
  · intro z; obtain ⟨n, hn⟩ := mem_iUnion.mp z.2; obtain ⟨a, ha⟩ := draw_onto_circle n hn
    exact ⟨axis n a, Subtype.ext ((onPlane_axis n a).trans ha)⟩

/-- **Coordinate axes and the planar Hawaiian earring are homeomorphic.** The union of
the coordinate circles of $(\mathbb R/\mathbb Z)^{\mathbb N}$, with its product subspace
topology, is homeomorphic to the union of the planar circles of center and radius
$1/(n+1)$. On axis $n$ the parameter $t$ maps to $(1-e^{2\pi i t})/(n+1)$; the common
zero maps to the origin. Here the plane is identified with $\mathbb C$.

Source: This coordinate homeomorphism is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 1.25, p. 49. -/
def planarHomeomorph : Axes ≃ₜ Plane := by
  let : CompactSpace Axes :=
    isCompact_univ_iff.mp (address_surj.range_eq ▸ isCompact_range address.continuous)
  have h := isHomeomorph_iff_continuous_bijective.mpr ⟨toPlane.continuous, toPlane_bijective⟩
  exact h.homeomorph toPlane

theorem planarHomeomorph_axis (n : ℕ) (a : AddCircle (1 : ℝ)) :
    (planarHomeomorph (axis n a)).val =
      ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * (1 - (AddCircle.toCircle a : ℂ)) := by
  change onPlane (axis n a) = _; rw [onPlane_axis, draw_some]
  simp [layer, angle, AddCircle.homeomorphCircle_apply]

private lemma anti : StrictAnti layer := fun i j h ↦ one_div_lt_one_div_of_lt (by positivity)
  (show (i : ℝ) + 1 < (j : ℝ) + 1 by exact_mod_cast Nat.add_lt_add_right h 1)

-- Clamp the affine parameter of the nth time slot to give a continuous phase at both seams.
private def clock (n : ℕ) : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one
  ((t.val - layer (n + 1)) / (layer n - layer (n + 1))), by apply continuous_projIcc.comp; fun_prop⟩
private lemma clock_left {t : I} {n : ℕ} (ht : t.val ≤ layer (n + 1)) : clock n t = 0 :=
  projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr (anti (Nat.lt_succ_self n)).le))
private lemma clock_right {t : I} {n : ℕ} (ht : layer n ≤ t.val) : clock n t = 1 :=
  projIcc_of_right_le zero_le_one ((one_le_div (sub_pos.mpr (anti (Nat.lt_succ_self n)))).mpr
    (sub_le_sub_right ht _))
private def run (z : ℕ → ℤ) (n : ℕ) : C(I, ℝ) :=
  ⟨fun t ↦ (clock n t).val * z n,
    (continuous_subtype_val.comp (clock n).continuous).mul continuous_const⟩
private lemma run_zero (z : ℕ → ℤ) (n : ℕ) : run z n 0 = 0 := by
  change ((clock n 0).val : ℝ) * _ = _; rw [clock_left (layer_pos _).le]; simp
private lemma run_one (z : ℕ → ℤ) (n : ℕ) : run z n 1 = z n := by
  have h : layer n ≤ (1 : I).val := by
    change 1 / (n + 1 : ℝ) ≤ 1; rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  change (clock n 1).val * _ = _; rw [clock_right h]; simp
private abbrev wrap : C(ℝ, T) := ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
private lemma wrap_int (a : ℤ) : wrap (a : ℝ) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨a, by simp⟩
private lemma active {z : ℕ → ℤ} {n : ℕ} {t : I} (h : wrap (run z n t) ≠ 0) :
    layer (n + 1) < t.val ∧ t.val < layer n := by
  constructor
  · by_contra! hn; apply h; change wrap ((clock n t).val * _) = _; rw [clock_left hn]; simp [wrap]
  · by_contra! hn; apply h; change wrap ((clock n t).val * _) = _
    rw [clock_right hn]; simp [wrap_int]

/-- **A loop realizing a prescribed sequence of turns.** For any integer sequence
$(k_n)$ there is a single based loop in the shrinking wedge which travels around circle
$n$ with signed winding $k_n$. In the coordinate model it traverses this circle between
times $1/(n+2)$ and $1/(n+1)$ and is constant in that coordinate at all other times.
No bound on the magnitudes or the support of the sequence is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. The time slots used here accumulate at
zero rather than one. -/
def turns (z : ℕ → ℤ) : Path origin origin where
  toFun t := ⟨fun n ↦ wrap (run z n t), by
    intro i j hi hj; obtain ⟨il, ir⟩ := active hi; obtain ⟨jl, jr⟩ := active hj
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (not_lt_of_ge (anti.antitone (Nat.succ_le_of_lt h)) (il.trans jr))
    · exact h
    · exact False.elim (not_lt_of_ge (anti.antitone (Nat.succ_le_of_lt h)) (jl.trans ir))⟩
  continuous_toFun := (continuous_pi fun i ↦ wrap.continuous.comp (run z i).continuous).subtype_mk _
  source' := Subtype.ext (funext fun i ↦ by change wrap (run z i 0) = 0; rw [run_zero]; rfl)
  target' := Subtype.ext (funext fun i ↦ by change wrap (run z i 1) = 0; rw [run_one, wrap_int])

-- The marked point is literally the origin in the plane, as the calculation below records.
@[expose] def base : Plane := planarHomeomorph origin
@[simp] theorem base_val : base.val = 0 := by
  change (planarHomeomorph origin).val = 0; rw [← axis_zero 0, planarHomeomorph_axis]; simp

/-- **Circle coordinates of the Hawaiian earring.** The $n$th coordinate maps the planar
earring to $\mathbb R/\mathbb Z$. It reads the oriented parameter of circle $n$ and
sends every other circle to zero. Each coordinate is continuous at the common basepoint
as well as away from it.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49, using the indicated parameterization of
each circle to identify its winding group with the integers. -/
def coordinate (n : ℕ) : C(Plane, T) := ⟨fun v ↦ (planarHomeomorph.symm v).val n,
  (continuous_apply n).comp (continuous_subtype_val.comp planarHomeomorph.symm.continuous)⟩

theorem coordinate_axis (n m : ℕ) (a : T) : coordinate n (planarHomeomorph (axis m a)) =
    if n = m then a else 0 := by
  change (planarHomeomorph.symm (planarHomeomorph _)).val n = _
  rw [planarHomeomorph.symm_apply_apply]; rfl

/-- **Product winding homomorphism of the planar shrinking wedge.** From the fundamental
group at the common origin, project each loop to each circle and take its signed winding
number. This defines a group homomorphism to the full product of countably many copies
of the additive group of integers, with no finite-support constraint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. -/
def winding : FundamentalGroup Plane base →* (ℕ → Multiplicative ℤ) where
  toFun g n := AddCircle.windingNumberIso _ (FundamentalGroup.map (coordinate n) base g)
  map_one' := by ext n; simp
  map_mul' g h := by ext n; simp

/-- **One loop realizes all the specified planar winding numbers.** For any integer
sequence $(k_n)$, transport its time-slotted loop from the coordinate model to the plane.
Its $n$th winding number is $k_n$ simultaneously for every $n$, including for sequences
of infinite support or unbounded magnitude.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. The time slots here accumulate at zero. -/
theorem winding_turns (z : ℕ → ℤ) (n : ℕ) :
    (winding (.fromPath (.mk ((turns z).map planarHomeomorph.continuous))) n).toAdd = z n := by
  let L : Path base base := (turns z).map planarHomeomorph.continuous
  let γ := L.map (coordinate n).continuous
  have e : ((↑) : ℝ → T) ∘ run z n = γ := by
    funext t; change wrap (run z n t) = (planarHomeomorph.symm (planarHomeomorph (turns z t))).val n
    rw [planarHomeomorph.symm_apply_apply]; rfl
  have h := AddCircle.windingNumber_eq_div γ (run z n) e
  rw [run_one, run_zero, sub_zero, div_one] at h
  exact_mod_cast h

/-- **The planar earring group surjects onto the full integer product.** For the union
of the planar circles of radius and center $1/(n+1)$ based at zero, the simultaneous
coordinate winding homomorphism onto $\prod_{n\ge0}\mathbb Z$ is surjective. This does
not identify the fundamental group with that abelian product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. -/
theorem winding_surjective : Surjective winding := by
  intro z
  refine ⟨.fromPath (.mk ((turns (fun n ↦ (z n).toAdd)).map planarHomeomorph.continuous)), ?_⟩
  funext n; exact winding_turns _ n

/-- **Small neighborhoods realize arbitrary tails of the winding sequence.** Let $U$ be
any neighborhood of zero in the planar shrinking wedge. There exists $N$ such that every
integer sequence vanishing at indices less than $N$ is realized by a loop whose entire
image lies in $U$. The winding numbers are measured in the whole earring, not in a
different fundamental group depending on $U$.

Source: This neighborhood form is derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 1.25, p. 49 and the small-circle observation on p. 63. -/
theorem small_windings {U : Set Plane} (hU : U ∈ 𝓝 base) :
    ∃ N : ℕ, ∀ z : ℕ → ℤ, (∀ i < N, z i = 0) → ∃ γ : Path base base,
      range γ ⊆ U ∧ ∀ n, (winding (.fromPath (.mk γ)) n).toAdd = z n := by
  obtain ⟨O, hOU, hO, ho⟩ := _root_.mem_nhds_iff.mp hU
  have h := hO.preimage planarHomeomorph.continuous
  obtain ⟨Q, hQ, h'⟩ := isOpen_induced_iff.mp h
  have mem : origin.val ∈ Q := by change origin ∈ Subtype.val ⁻¹' Q; rw [h']; exact ho
  obtain ⟨S, V, hV, sub⟩ := isOpen_pi_iff.mp hQ origin.val mem
  refine ⟨S.sup id + 1, fun z hz ↦ ⟨(turns z).map planarHomeomorph.continuous, ?_, winding_turns z⟩⟩
  rintro _ ⟨t, rfl⟩; apply hOU; change turns z t ∈ planarHomeomorph ⁻¹' O; rw [← h']; apply sub
  intro i hi; have eq := hz i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  change wrap ((clock i t).val * z i) ∈ V i; rw [eq]; simpa [origin, wrap] using (hV i hi).2

/-- **The shrinking wedge has an uncountable fundamental group.** The fundamental group
of the planar union of circles of center and radius $1/(n+1)$, based at zero, is not
countable.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. -/
theorem uncountable_fundamentalGroup : Uncountable (FundamentalGroup Plane base) := by
  let : Uncountable (ℕ → Multiplicative ℤ) := ⟨fun h ↦ by
    obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Multiplicative ℤ) inferInstance h
    obtain ⟨n, e⟩ := hf (fun i ↦ Multiplicative.ofAdd ((f i i).toAdd + 1))
    have h := congrArg (fun g : ℕ → Multiplicative ℤ ↦ (g n).toAdd) e
    change (f n n).toAdd = (f n n).toAdd + 1 at h; omega⟩
  exact winding_surjective.uncountable

/-- **Small earring loops need not contract even in the whole space.** The planar
shrinking wedge of circles is not semilocally simply connected. At the common origin
there is no neighborhood in which every based loop is nullhomotopic in the earring.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 63, for the shrinking wedge of Example 1.25, p. 49. -/
theorem not_semilocallySimplyConnected : ¬SemilocallySimplyConnectedSpace Plane := by
  intro h; obtain ⟨U, hU, hh⟩ := h.exists_mem_nhds base
  obtain ⟨N, H⟩ := small_windings hU
  let z (i : ℕ) : ℤ := if i = N then 1 else 0
  obtain ⟨γ, hi, hw⟩ := H z (fun i h ↦ ite_eq_right h.ne)
  have e : FundamentalGroup.fromPath (.mk γ) = (1 : FundamentalGroup Plane base) :=
    congrArg FundamentalGroup.fromPath (Quotient.sound (hh γ (fun t ↦ hi (mem_range_self t))))
  have bad := hw N; rw [e, map_one] at bad; change (0 : ℤ) = z N at bad; simp [z] at bad

/-- **Continuous realization of winding sequences by loops.** With the product of the
discrete topologies on the integer coordinates, the prescribed-turn loops depend
continuously on their sequence in the compact-open based loop space of the planar
earring. This assertion is about loop representatives, not a homomorphism from the
integer product to the fundamental group.

Source: Continuity in the whole sequence is derived here for the realization in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. -/
def realize : C((ℕ → ℤ), Path base base) := ⟨fun z ↦ (turns z).map planarHomeomorph.continuous, by
  apply Path.continuous_uncurry_iff.mp
  apply planarHomeomorph.continuous.comp (f := fun z : (ℕ → ℤ) × I ↦ turns z.1 z.2)
  apply Continuous.subtype_mk; apply continuous_pi; intro n
  exact wrap.continuous.comp (((continuous_subtype_val.comp (clock n).continuous).comp
    continuous_snd).mul ((continuous_of_discreteTopology : Continuous ((↑) : ℤ → ℝ)).comp
      ((continuous_apply n).comp continuous_fst)))⟩

theorem realize_winding (z : ℕ → ℤ) (n : ℕ) :
    (winding (.fromPath (.mk (realize z))) n).toAdd = z n := winding_turns z n

theorem coordinate_realize (z : ℕ → ℤ) (n : ℕ) (t : I) :
    let lo := 1 / (n + 2 : ℝ)
    let hi := 1 / (n + 1 : ℝ)
    let phase := projIcc 0 1 zero_le_one ((t.val - lo) / (hi - lo))
    coordinate n (realize z t) = ((phase.val * (z n : ℝ) : ℝ) : T) := by
  change (planarHomeomorph.symm (planarHomeomorph (turns z t))).val n = _
  rw [planarHomeomorph.symm_apply_apply]; change wrap ((clock n t).val * _) = _
  simp [clock, layer]; ring_nf

private lemma coord_base (n : ℕ) : coordinate n base = 0 := by
  change (planarHomeomorph.symm (planarHomeomorph origin)).val n = 0
  rw [planarHomeomorph.symm_apply_apply]; rfl

-- Lift the family of all projected loops at once; evaluation of its endpoint is continuous.
private theorem continuous_index (n : ℕ) : Continuous (fun γ : Path base base ↦
    (winding (.fromPath (.mk γ)) n).toAdd) := by
  let H : C(I × Path base base, T) := ⟨fun z ↦ coordinate n (z.2 z.1),
    (coordinate n).continuous.comp (continuous_eval.comp (continuous_snd.prodMk continuous_fst))⟩
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have init (γ : Path base base) : H (0, γ) = wrap 0 := by
    change coordinate n (γ 0) = 0; rw [γ.source, coord_base]
  let L := cov.liftHomotopy H (ContinuousMap.const _ (0 : ℝ)) init
  apply Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.mpr
  apply (L.continuous.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)).congr
  intro γ
  let f : C(I, ℝ) := L.comp ((ContinuousMap.id I).prodMk (.const _ γ))
  have eq : ((↑) : ℝ → T) ∘ f = γ.map (coordinate n).continuous :=
    funext fun t ↦ congr_fun (cov.liftHomotopy_lifts H _ init) (t, γ)
  have w := AddCircle.windingNumber_eq_div (γ.map (coordinate n).continuous) f eq
  have f0 : f 0 = 0 := cov.liftHomotopy_zero H _ init γ
  rw [f0, sub_zero, div_one] at w; exact w.symm

/-- **The winding sequence is a continuous retract of the based loop space.** On the
compact-open based loop space of the planar earring, simultaneous winding is continuous
into the countable product of discrete integer groups. It has a continuous right inverse
sending each sequence to a prescribed-turn loop. This is a retraction statement on the
level of spaces and does not assert a splitting of groups.

Source: This topological refinement is derived here from the winding construction in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49. -/
theorem loop_retraction : ∃ r : C(Path base base, ℕ → ℤ),
    (∀ γ n, r γ n = (winding (.fromPath (.mk γ)) n).toAdd) ∧ LeftInverse r realize :=
  ⟨⟨fun γ n ↦ (winding (.fromPath (.mk γ)) n).toAdd, continuous_pi continuous_index⟩,
    fun _ _ ↦ rfl, fun z ↦ funext (winding_turns z)⟩

-- Every point is joined to the origin along its own circle.
instance instPathConnectedSpacePlane : PathConnectedSpace Plane := by
  have joined (x : Plane) : Joined base x := by
    obtain ⟨n, a, e⟩ := axes_cases (planarHomeomorph.symm x)
    have px : planarHomeomorph (axis n a) = x := e ▸ planarHomeomorph.apply_symm_apply x
    have γ := ((PathConnectedSpace.joined (0 : T) a).map (axis n).continuous).map
      planarHomeomorph.continuous
    rw [axis_zero, px] at γ; exact γ
  exact ⟨⟨base⟩, fun x y ↦ (joined x).symm.trans (joined y)⟩

end HawaiianEarring
