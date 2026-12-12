/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Regeneration process for evolutionary innovation

In Knoll and Nowak's regeneration process, a new function needs a target sequence that is `k`
mutational steps from a starting sequence, and only the target is favoured by selection. The
classes are the wild type, class `0`, and the sequences of the search: the starting sequence is
produced from the wild type at rate `w`, forming class `1`; a sequence of class `i ≥ 1` takes one
more step towards the target at rate `u`, moving to class `i + 1`, and is destroyed by an
inactivating mutation at rate `v`, returning to class `0`. Under neutrality the class
frequencies `x_i` change only by these flows; ignoring the target class, the classes are
`0, 1, 2, …`.

For positive rates, the steady states (zero net flow into every class) are the multiples of
`x_0 = v / (v + w)`, `x_i = (w / u) (v / (v + w)) (u / (v + u))^i` for `i ≥ 1`, which is the only
steady state of total frequency `1`. Its frequencies decay geometrically, `x_{i+1} = r x_i` for
`i ≥ 1` with `r = u / (u + v)`, and the forward flux out of class `k ≥ 1`, `u x_k`, is
`w (v / (v + w)) r^k`. For `w = v = 10⁻⁷` and `u = 10⁻⁹`, `x_10 = 50 / 101^10`, between
`4.52 × 10⁻¹⁹` and `4.53 × 10⁻¹⁹`.

## Main definitions

* `netFlow w u v x`: the net flow into each class.
* `IsSteadyState w u v x`: the net flow into every class is `0`.
* `steadyState w u v`: the frequencies `x_0 = v / (v + w)` and
  `x_i = (w / u) (v / (v + w)) (u / (v + u))^i`.

## Main results

* `isSteadyState_iff`: for positive rates, the steady states are the multiples of
  `steadyState w u v`.
* `hasSum_steadyState`, `steadyState_pos`: `steadyState w u v` is a probability vector with
  positive entries.
* `existsUnique_steadyState`: **it is the only steady state of total frequency `1`**.
* `steadyState_succ`: the frequencies decay geometrically with ratio `u / (u + v)`.
* `forwardFlux_steadyState`: the forward flux out of class `k ≥ 1` and its reciprocal.
* `steadyState_example`: the numerical example `w = v = 10⁻⁷`, `u = 10⁻⁹`.

## Implementation notes

The frequencies are real sequences `x : ℕ → ℝ` indexed by the classes, and the flow into class
`0` from the classes `j ≥ 1` is the series `∑' j, x (j + 1)`, which is `0` for a non-summable
sequence; every steady state for positive rates is summable (`isSteadyState_iff`). The
definitions take any real rates, with a quotient by `0` read as `0`; the theorems other than
`steadyState_succ` take positive rates. The steady
states are not assumed nonnegative: the uniqueness theorem covers every real sequence with
`HasSum x 1`.

Knoll and Nowak describe the process in words, with `k` steps to a target class, state the
steady-state frequencies under neutrality, and give the numerical example, with `x_10` "about
`5 × 10⁻¹⁹`". The flow equations, that their frequencies form a steady state, its uniqueness,
the geometric decay and the forward flux are derived here. Their conclusion that the search time
is exponential in `k` but not in the gene length `L`, as only polynomially many searches in `L`
are needed, concerns searches in sequence space, which this model does not describe, and is not
stated here.

## References

* A. H. Knoll and M. A. Nowak, *The timetable of evolution*, Sci. Adv. 3 (2017) e1603076:
  section "A theoretical framework for the evolutionary timetable", Fig. 3 ("The regeneration
  process") and its legend.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RegenerationProcess

/-- **Net flow of the regeneration process.** For real rates $w$, $u$, $v$ and class
frequencies $x : \mathbb{N} \to \mathbb{R}$, the net flow into class $0$ is
$v \sum_{j \ge 1} x_j - w x_0$, into class $1$ it is $w x_0 - (u + v) x_1$, and into class
$i + 2$ it is $u x_{i+1} - (u + v) x_{i+2}$, with the sum $\sum_{j \ge 1} x_j$ read as $0$ when
the series does not converge absolutely.

Source: introduced here, for the regeneration process of A. H. Knoll and M. A. Nowak, *The
timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3 and its legend), with the wild type
as class $0$, the starting sequence as class $1$, and a destroyed search returning to class $0$,
the reading under which the frequencies stated there form a steady state; it is stated there in
words, with $k$ steps to a target class: the starting condition is generated at rate $w$, each
step occurs at rate $u$, and inactivating mutations at rate $v$ destroy the search. -/
noncomputable def netFlow (w u v : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => v * ∑' j, x (j + 1) - w * x 0
  | 1 => w * x 0 - (u + v) * x 1
  | i + 2 => u * x (i + 1) - (u + v) * x (i + 2)

/-- **Steady state of the regeneration process.** For real rates $w$, $u$, $v$, class
frequencies $x : \mathbb{N} \to \mathbb{R}$ form a steady state when the net flow
`netFlow w u v x i` into every class $i$ is $0$.

Source: introduced here, for the steady state of the regeneration process of A. H. Knoll and
M. A. Nowak, *The timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend: "At
steady state and assuming neutrality"), which is stated there without equations. -/
def IsSteadyState (w u v : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ i, netFlow w u v x i = 0

/-- **Steady-state frequencies of the regeneration process.** For real rates $w$, $u$, $v$,
`steadyState w u v` is the sequence $(x_i)_{i \ge 0}$ with $x_0 = \frac{v}{v + w}$ and,
for $i \ge 1$, $x_i = \frac{w}{u} \cdot \frac{v}{v + w} \cdot \left(\frac{u}{v + u}\right)^i$,
with a quotient by $0$ read as $0$.

Source: introduced here, for the steady-state frequencies of A. H. Knoll and M. A. Nowak, *The
timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend: "x₀ = v/(v + w) and
xᵢ = (w/u)(v/(v + w))(u/(v + u))ⁱ"), which are stated there as the frequencies of the wild type
and of the intermediate steps at steady state, assuming neutrality. -/
noncomputable def steadyState (w u v : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then v / (v + w) else w / u * (v / (v + w)) * (u / (v + u)) ^ i

variable {w u v : ℝ}

private theorem steadyState_zero : steadyState w u v 0 = v / (v + w) := by
  simp [steadyState]

private theorem steadyState_add_one (i : ℕ) :
    steadyState w u v (i + 1) = w / u * (v / (v + w)) * (u / (v + u)) ^ (i + 1) := by
  simp [steadyState]

-- The net flow is linear in the frequencies.
private theorem netFlow_smul (c : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    netFlow w u v (c • x) i = c * netFlow w u v x i := by
  match i with
  | 0 =>
    simp only [netFlow, Pi.smul_apply, smul_eq_mul]
    rw [tsum_mul_left]
    ring
  | 1 =>
    simp only [netFlow, Pi.smul_apply, smul_eq_mul]
    ring
  | i + 2 =>
    simp only [netFlow, Pi.smul_apply, smul_eq_mul]
    ring

-- The intermediate classes have total frequency `w / (v + w)`.
private theorem hasSum_add_one (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) :
    HasSum (fun j => steadyState w u v (j + 1)) (w / (v + w)) := by
  have hvu : 0 < v + u := by linarith
  have hr0 : 0 ≤ u / (v + u) := by positivity
  have hr1 : u / (v + u) < 1 := by rw [div_lt_one hvu]; linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
    (w / u * (v / (v + w)) * (u / (v + u)))
  have hfun : (fun j => steadyState w u v (j + 1)) =
      fun j => w / u * (v / (v + w)) * (u / (v + u)) * (u / (v + u)) ^ j := by
    funext j
    rw [steadyState_add_one, pow_succ']
    ring
  have hsub : 1 - u / (v + u) = v / (v + u) := by
    field_simp
    ring
  rw [hfun]
  convert h using 1
  rw [hsub]
  field_simp

/-- **The steady-state frequencies sum to `1`.** For positive rates `w`, `u` and `v`, the
frequencies `steadyState w u v` form a convergent series with sum `1`.

Source: derived here, for the steady-state frequencies of A. H. Knoll and M. A. Nowak, *The
timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend): the intermediate classes
sum to `(w / u) (v / (v + w)) (u / v) = w / (v + w)`, a geometric series. -/
theorem hasSum_steadyState (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) :
    HasSum (steadyState w u v) 1 := by
  have hvw : v + w ≠ 0 := by positivity
  have h := (hasSum_nat_add_iff (f := steadyState w u v) 1).1 (hasSum_add_one hw hu hv)
  rw [Finset.sum_range_one, steadyState_zero, ← add_div, add_comm w v, div_self hvw] at h
  exact h

/-- **The steady-state frequencies are positive.** For positive rates `w`, `u` and `v`,
`0 < steadyState w u v i` for every class `i`.

Source: derived here, for the steady-state frequencies of A. H. Knoll and M. A. Nowak, *The
timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend). -/
theorem steadyState_pos (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (i : ℕ) :
    0 < steadyState w u v i := by
  unfold steadyState
  split_ifs <;> positivity

-- The closed form is a steady state.
private theorem isSteadyState_steadyState (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) :
    IsSteadyState w u v (steadyState w u v) := by
  have hvw : v + w ≠ 0 := by positivity
  have hvu : v + u ≠ 0 := by positivity
  intro i
  match i with
  | 0 =>
    simp only [netFlow]
    rw [(hasSum_add_one hw hu hv).tsum_eq, steadyState_zero]
    ring
  | 1 =>
    simp only [netFlow]
    have h1 : (u + v) * steadyState w u v (0 + 1) = w * (v / (v + w)) := by
      rw [steadyState_add_one, pow_one, add_comm u v]
      field_simp
    rw [steadyState_zero, h1, sub_self]
  | i + 2 =>
    simp only [netFlow]
    have hs : steadyState w u v (i + 2) = steadyState w u v (i + 1) * (u / (v + u)) := by
      rw [steadyState_add_one, steadyState_add_one, pow_succ _ (i + 1)]
      ring
    have hr : (u + v) * (u / (v + u)) = u := by
      rw [add_comm u v]
      field_simp
    rw [hs]
    linear_combination (-steadyState w u v (i + 1)) * hr

/-- **The steady states are the multiples of the closed form.** For positive rates `w`, `u` and
`v`, class frequencies `x : ℕ → ℝ` form a steady state of the regeneration process if and only
if `x = c • steadyState w u v` for some real `c`.

Source: derived here, for the steady state of A. H. Knoll and M. A. Nowak, *The timetable of
evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend): the balance of class `1` gives
`x_1 = w x_0 / (u + v)`, that of class `i + 2` gives `x_{i+2} = u x_{i+1} / (u + v)`, and the
balance of class `0` then holds, as the closed form is a steady state and the net flow is
linear. -/
theorem isSteadyState_iff (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) {x : ℕ → ℝ} :
    IsSteadyState w u v x ↔ ∃ c : ℝ, x = c • steadyState w u v := by
  have hvw : v + w ≠ 0 := by positivity
  have hvu : v + u ≠ 0 := by positivity
  have huv : u + v ≠ 0 := by positivity
  constructor
  · intro hx
    have hu0 : u ≠ 0 := hu.ne'
    have hrec : ∀ i : ℕ, x (i + 1) = x 0 * (w / u) * (u / (v + u)) ^ (i + 1) := by
      intro i
      induction i with
      | zero =>
        have h1 := hx 1
        simp only [netFlow] at h1
        change x 1 = x 0 * (w / u) * (u / (v + u)) ^ 1
        rw [pow_one, show x 0 * (w / u) * (u / (v + u)) = x 0 * w / (v + u) by field_simp,
          eq_div_iff hvu]
        linear_combination (-1 : ℝ) * h1
      | succ i ih =>
        have h2 := hx (i + 2)
        simp only [netFlow] at h2
        change x (i + 2) = x 0 * (w / u) * (u / (v + u)) ^ (i + 1 + 1)
        rw [pow_succ, ← mul_assoc, ← ih, mul_div_assoc', eq_div_iff hvu]
        linear_combination (-1 : ℝ) * h2
    refine ⟨x 0 * ((v + w) / v), funext fun i => ?_⟩
    rcases i with _ | i
    · simp only [Pi.smul_apply, smul_eq_mul, steadyState_zero]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, steadyState_add_one, hrec i]
      field_simp
  · rintro ⟨c, rfl⟩ i
    rw [netFlow_smul, isSteadyState_steadyState hw hu hv i, mul_zero]

/-- **The steady state of total frequency `1` is unique.** For positive rates `w`, `u` and `v`,
`steadyState w u v` is the only `x : ℕ → ℝ` that is a steady state of the regeneration process
and forms a convergent series with sum `1`.

Source: A. H. Knoll and M. A. Nowak, *The timetable of evolution*, Sci. Adv. 3 (2017) e1603076
(Fig. 3, legend: the frequencies at steady state, assuming neutrality, are
`x₀ = v/(v + w)` and `xᵢ = (w/u)(v/(v + w))(u/(v + u))ⁱ`); derived here: that these frequencies
form a steady state, and that it is the only one of total frequency `1`, from
`isSteadyState_iff` and `hasSum_steadyState`. -/
theorem existsUnique_steadyState (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) :
    ∃! x : ℕ → ℝ, IsSteadyState w u v x ∧ HasSum x 1 := by
  refine ⟨steadyState w u v, ⟨isSteadyState_steadyState hw hu hv, hasSum_steadyState hw hu hv⟩,
    fun x ⟨hx, hsum⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := (isSteadyState_iff hw hu hv).1 hx
  have hc : HasSum (c • steadyState w u v) (c * 1) := (hasSum_steadyState hw hu hv).mul_left c
  have h1 : c = 1 := by
    have := hsum.unique hc
    linarith
  rw [h1, one_smul]

/-- **The steady-state frequencies decay geometrically.** For rates `w u v : ℝ`,
`steadyState w u v (i + 1) = (u / (u + v)) steadyState w u v i` for every class `i ≥ 1`, with a
quotient by `0` read as `0`, as in `steadyState`.

Source: derived here, for the steady-state frequencies of A. H. Knoll and M. A. Nowak, *The
timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend), whose intermediate
frequencies are a constant times `(u / (v + u))ⁱ`. -/
theorem steadyState_succ {i : ℕ} (hi : 1 ≤ i) :
    steadyState w u v (i + 1) = u / (u + v) * steadyState w u v i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [steadyState_add_one, steadyState_add_one, pow_succ _ (j + 1), add_comm u v]
  ring

/-- **Forward flux out of a class.** For positive rates `w`, `u` and `v` and a class `k ≥ 1`, the
flux `u x_k` out of class `k` towards the target at the steady-state frequencies is

`u * steadyState w u v k = w (v / (v + w)) (u / (u + v))^k`,

and its reciprocal is `(v + w) / (w v) ((u + v) / u)^k`.

Source: derived here, for the steady-state frequencies of A. H. Knoll and M. A. Nowak, *The
timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend), where each step towards
the target occurs at rate `u`. -/
theorem forwardFlux_steadyState (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) {k : ℕ} (hk : 1 ≤ k) :
    u * steadyState w u v k = w * (v / (v + w)) * (u / (u + v)) ^ k ∧
      (u * steadyState w u v k)⁻¹ = (v + w) / (w * v) * ((u + v) / u) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hflux : u * steadyState w u v (j + 1) = w * (v / (v + w)) * (u / (u + v)) ^ (j + 1) := by
    rw [steadyState_add_one, add_comm u v]
    field_simp
  refine ⟨hflux, ?_⟩
  rw [hflux, div_pow, div_pow]
  field_simp

/-- **The numerical example.** For `w = v = 10⁻⁷` and `u = 10⁻⁹`, the steady-state frequency of
class `10` is `50 / 101^10`, which lies strictly between `4.52 × 10⁻¹⁹` and `4.53 × 10⁻¹⁹`, and in
a population of `10³⁰` cells it is the frequency of more than `10¹¹` cells:

`10¹¹ < 10³⁰ · steadyState 10⁻⁷ 10⁻⁹ 10⁻⁷ 10`.

Source: A. H. Knoll and M. A. Nowak, *The timetable of evolution*, Sci. Adv. 3 (2017) e1603076
(Fig. 3, legend: for `w = 10⁻⁷`, `u = 10⁻⁹` and `v = 10⁻⁷` per cell division, cells that have
made as many as `10` steps toward the target have a frequency of about `5 × 10⁻¹⁹` and are
present in a population of the order of `10³⁰` cells); derived here: the exact value and the
bounds. -/
theorem steadyState_example :
    steadyState (1 / 10 ^ 7) (1 / 10 ^ 9) (1 / 10 ^ 7) 10 = 50 / 101 ^ 10 ∧
      452 / 10 ^ 21 < steadyState (1 / 10 ^ 7) (1 / 10 ^ 9) (1 / 10 ^ 7) 10 ∧
      steadyState (1 / 10 ^ 7) (1 / 10 ^ 9) (1 / 10 ^ 7) 10 < 453 / 10 ^ 21 ∧
      10 ^ 11 < 10 ^ 30 * steadyState (1 / 10 ^ 7) (1 / 10 ^ 9) (1 / 10 ^ 7) 10 := by
  have h : steadyState (1 / 10 ^ 7) (1 / 10 ^ 9) (1 / 10 ^ 7) 10 = 50 / 101 ^ 10 := by
    norm_num [steadyState]
  refine ⟨h, ?_, ?_, ?_⟩ <;> rw [h] <;> norm_num

end Domains.Biology.PopulationGenetics.RegenerationProcess
