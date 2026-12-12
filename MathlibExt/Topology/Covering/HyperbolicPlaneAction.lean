/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A covering action with non-Hausdorff orbit space

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Proposition 1.40, p. 72, and Exercise 25, p. 81.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Set Filter Topology

namespace HyperbolicPlaneAction

abbrev Plane := {z : ℝ × ℝ // z ≠ 0}

abbrev period := Real.log 2
lemma period_pos : 0 < period := Real.log_pos (by norm_num)

/-- **Opposite dilations of the two coordinates of the punctured plane.**
At time $t$, multiply the first coordinate by $2^t$ and the second by $2^{-t}$. At time one
this sends $(x,y)$ to $(2x,y/2)$; the origin is omitted.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, for the stated time-one map and its
integer iterates. The real-time extension is derived here. -/
@[expose] def move (t : ℝ) (z : Plane) : Plane :=
  ⟨(Real.exp (t * period) * z.val.1, Real.exp (-t * period) * z.val.2), by
    intro he; apply z.property; apply Prod.ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst he)).resolve_left (Real.exp_ne_zero _)
    · exact (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left (Real.exp_ne_zero _)⟩

lemma move_zero (z : Plane) : move 0 z = z := by apply Subtype.ext; simp [move]
lemma move_add (s t : ℝ) (z : Plane) : move (s + t) z = move s (move t z) := by
  apply Subtype.ext; simp [move, add_mul, Real.exp_add, mul_assoc, mul_left_comm]

lemma continuous_move : Continuous (fun q : ℝ × Plane => move q.1 q.2) := by
  unfold move; fun_prop

scoped instance dilationAction : AddAction ℤ Plane where
  vadd n z := move n z
  zero_vadd z := by change move ((0 : ℤ) : ℝ) z = z; simpa using move_zero z
  add_vadd n m z := by
    change move ((n + m : ℤ) : ℝ) z = move n (move m z); rw [Int.cast_add, move_add]

scoped instance continuousDilation : ContinuousConstVAdd ℤ Plane :=
  ⟨fun n => continuous_move.comp ((continuous_const (y := (n : ℝ))).prodMk continuous_id)⟩

lemma one_vadd (z : Plane) : ((1 : ℤ) +ᵥ z).val = (2 * z.val.1, z.val.2 / 2) := by
  change (move ((1 : ℤ) : ℝ) z).val = _
  rw [Int.cast_one]
  simp [move, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), period, div_eq_inv_mul]

/-- **The orbit space for hyperbolic dilation of the punctured plane.**
Identify two nonzero points of the real plane when one is obtained from the other by an
integer number of iterations of the dilation $(x,y)\mapsto(2x,y/2)$ or its inverse.
Give the resulting set of orbits the quotient topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, for this orbit space. -/
abbrev Space := AddAction.orbitRel.Quotient ℤ Plane
abbrev project : Plane → Space := Quotient.mk _

lemma project_eq_iff (x y : Plane) : project x = project y ↔ ∃ n : ℤ, move n y = x :=
  Quotient.eq

lemma project_move (n : ℤ) (z : Plane) : project (move n z) = project z :=
  (project_eq_iff ..).mpr ⟨n, rfl⟩

-- With the negative sign on the vertical log coordinate, both coordinates advance by n.
abbrev coord (vertical : Bool) (z : Plane) : ℝ := if vertical then z.val.2 else z.val.1
lemma continuous_coord (v : Bool) : Continuous (coord v) := by
  cases v
  · exact continuous_fst.comp continuous_subtype_val
  · exact continuous_snd.comp continuous_subtype_val
lemma coord_move (v : Bool) (s : ℝ) (z : Plane) :
    coord v (move s z) = Real.exp ((if v then -s else s) * period) * coord v z := by cases v <;> rfl

def clock (v : Bool) (z : Plane) : ℝ :=
  (if v then -Real.log (coord v z) else Real.log (coord v z)) / period

lemma continuousAt_clock (v : Bool) (z : Plane) (hz : coord v z ≠ 0) :
    ContinuousAt (clock v) z := by
  have h := (Real.continuousAt_log hz).comp (continuous_coord v).continuousAt
  cases v
  · exact h.div_const _
  · exact h.neg.div_const _

/-- **Translation of the log coordinate under dilation.**
At points whose chosen coordinate is nonzero, time $s$ adds $s$ to the normalized log
coordinate. This coordinate is $\log|x|/\log 2$ on the horizontal side and
$-\log|y|/\log 2$ on the vertical side.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, for the dilation and its covering action
posed there. The sign choice, normalization and real-time identity are derived here. -/
lemma clock_move (v : Bool) (z : Plane) (hz : coord v z ≠ 0) (s : ℝ) :
    clock v (move s z) = clock v z + s := by
  unfold clock; rw [coord_move, Real.log_mul (Real.exp_ne_zero _) hz, Real.log_exp]
  cases v <;> dsimp <;> field_simp [period_pos.ne'] <;> ring

private lemma coord_ne_zero (z : Plane) : ∃ v, coord v z ≠ 0 := by
  by_cases h : z.val.1 = 0
  · exact ⟨true, fun he => z.property (Prod.ext h he)⟩
  · exact ⟨false, h⟩

/-- **Hyperbolic dilation gives a covering action on the punctured plane.**
The orbit projection for the integer iterates of $(x,y)\mapsto(2x,y/2)$ is a quotient
covering map: it identifies precisely the orbits and each point upstairs has a neighborhood
disjoint from all its nonidentity translates.

Source: This covering-space action is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81; see Proposition 1.40, p. 72, for the quotient covering. -/
theorem quotientCovering : IsAddQuotientCoveringMap project ℤ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint z := by
    obtain ⟨v, hv⟩ := coord_ne_zero z
    let w := clock v z
    let U := {x | coord v x ≠ 0} ∩ (clock v ⁻¹' Ioo (w - 1 / 2) (w + 1 / 2))
    have hU : U ∈ 𝓝 z := inter_mem ((isOpen_ne.preimage (continuous_coord v)).mem_nhds hv)
      ((continuousAt_clock v z hv).preimage_mem_nhds (Ioo_mem_nhds (by dsimp [w]; linarith)
        (by dsimp [w]; linarith)))
    refine ⟨U, hU, ?_⟩
    rintro n ⟨_, ⟨x, hx, rfl⟩, hy⟩
    have h := clock_move v x hx.1 (n : ℝ)
    have hy' : w - 1 / 2 < clock v (move n x) ∧ clock v (move n x) < w + 1 / 2 := hy.2
    have hx' : w - 1 / 2 < clock v x ∧ clock v x < w + 1 / 2 := hx.2
    have lo : (-1 : ℝ) < n := by linarith [hy'.1, hx'.2]
    have hi : (n : ℝ) < 1 := by linarith [hy'.2, hx'.1]
    have h1 : (-1 : ℤ) < n := by exact_mod_cast lo
    have h2 : n < (1 : ℤ) := by exact_mod_cast hi
    omega

-- Parameterize the two punctured axes for the nonseparation statement.
@[expose] def horizontal (a : ℝ) (ha : a ≠ 0) : Plane := ⟨(a, 0), fun h => ha (congrArg Prod.fst h)⟩
@[expose] def vertical (b : ℝ) (hb : b ≠ 0) : Plane := ⟨(0, b), fun h => hb (congrArg Prod.snd h)⟩

lemma axes_ne (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    project (horizontal a ha) ≠ project (vertical b hb) := by
  intro h; obtain ⟨n, e⟩ := (project_eq_iff ..).mp h
  have he := congrArg (fun z : Plane => z.val.1) e
  exact ha (by simpa [move, horizontal, vertical] using he.symm)

/-- **Axis orbits in the dilation quotient cannot be separated.**
Every orbit on the punctured horizontal axis is distinct from every orbit on the punctured
vertical axis, but a single sequence in the quotient converges to both. This holds on all
four signed half-axes and for arbitrary nonzero representatives on them.

Source: Failure of Hausdorff separation for this quotient is posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.3, Exercise 25, p. 81. The simultaneous limits for all axis pairs are
derived here. -/
theorem axis_limits (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    project (horizontal a ha) ≠ project (vertical b hb) ∧ ∃ u : ℕ → Space,
      Tendsto u atTop (𝓝 (project (horizontal a ha))) ∧
      Tendsto u atTop (𝓝 (project (vertical b hb))) := by
  let k (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * period)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * period) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const period_pos
  have hk : Tendsto k atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_mul, Function.comp_def] using (tendsto_neg_atTop_atBot.comp ht)
  let seq₁ (n : ℕ) : Plane := ⟨(a, k n * b), fun h => ha (congrArg Prod.fst h)⟩
  let seq₂ (n : ℕ) : Plane := ⟨(k n * a, b), fun h => hb (congrArg Prod.snd h)⟩
  have h₁ : Tendsto seq₁ atTop (𝓝 (horizontal a ha)) :=
    tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds (by simpa using hk.mul_const b))
  have hka : Tendsto (fun n => k n * a) atTop (𝓝 0) := by simpa using hk.mul_const a
  have h₂ : Tendsto seq₂ atTop (𝓝 (vertical b hb)) :=
    tendsto_subtype_rng.mpr (hka.prodMk_nhds tendsto_const_nhds)
  have he (n : ℕ) : move ((-(n : ℤ) : ℤ) : ℝ) (seq₁ n) = seq₂ n := by
    apply Subtype.ext; apply Prod.ext
    · simp [move, seq₁, seq₂, k]
    · simp [move, seq₁, seq₂, k, ← mul_assoc, ← Real.exp_add]
  have hv := quotientCovering.continuous.continuousAt.tendsto.comp h₂
  refine ⟨axes_ne a b ha hb, project ∘ seq₁, quotientCovering.continuous.tendsto _ |>.comp h₁,
    hv.congr fun n => ?_⟩
  change project (seq₂ n) = project (seq₁ n); rw [← he, project_move]

/-- **The orbit space of the punctured-plane dilation is not Hausdorff.**
The orbit space of $(x,y)\mapsto(2x,y/2)$ on the punctured real plane is not Hausdorff.

Source: This failure of Hausdorff separation is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. -/
theorem not_t2Space : ¬T2Space Space := by
  intro h; obtain ⟨hne, u, hu, hv⟩ := axis_limits 1 1 one_ne_zero one_ne_zero
  exact hne (tendsto_nhds_unique hu hv)

end HyperbolicPlaneAction
