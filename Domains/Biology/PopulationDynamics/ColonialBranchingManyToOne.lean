/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Tree.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resource-biased sampling in a colonial branching population

The additive generator acts on a single-colony test and depends on the current total resource.
For a finite genealogy of conservative fissions the two traversals below are independent: one
visits both daughters, the other chooses one daughter using the split proportions. A test may
inspect the complete left/right address, even when several terminal colonies have the same mass.
-/

@[expose] public section

namespace Domains.Biology.ColonialBranching

open MeasureTheory

/-- The first-moment generator on an additive test `f` at mass `x`, with total resource `R`:
`ax f′(x) + σ²x² f″(x)/2 + (λx/R) ∫[f(θx)+f((1−θ)x)−f(x)] dq − μ f(x)`.
In the model `f` is twice continuously differentiable, `q` is a split-fraction law, `x,R > 0`,
and `a, μ, λ, σ` are positive. The expression also uses Lean's total derivative, integral and
division outside those conditions. Shared noise does not affect this one-coordinate variance.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, §§2.1, 4.2.1
(the weak equation for additive tests, including its second derivative). -/
noncomputable def additiveGenerator (a μ lam σ R : ℝ) (q : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * x * deriv f x + σ ^ 2 * x ^ 2 / 2 * deriv (deriv f) x +
    lam * x / R * (∫ θ, f (θ * x) + f ((1 - θ) * x) - f x ∂q) - μ * f x

/-- For arbitrary real coefficients, total resource `R`, mass `x` and measure `q`, the identity
resource test has generator `(a−μ)x`. Each fission has zero net mass change, even at the endpoints.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, §4.2.1. -/
theorem additiveGenerator_id (a μ lam σ R : ℝ) (q : Measure ℝ) (x : ℝ) :
    additiveGenerator a μ lam σ R q id x = (a - μ) * x := by
  have h (θ : ℝ) : θ * x + (1 - θ) * x - x = 0 := by ring
  simp [additiveGenerator, deriv_id', h, sub_mul]

/-- For a finite collection `S` of real masses, every choice of real coefficients and split
measure `q`, the sum of the individual resource drifts is `(a−μ)R` with `R = ∑ xᵢ`. This
includes the empty population, whose resource and drift are both zero.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, §4.2.1. -/
theorem biomass_generator {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a μ lam σ : ℝ)
    (q : Measure ℝ) :
    ∑ i ∈ S, additiveGenerator a μ lam σ (∑ j ∈ S, x j) q id (x i) =
      (a - μ) * ∑ i ∈ S, x i := by
  simp only [additiveGenerator_id, Finset.mul_sum]

/-- At a frozen finite population `S` of masses `x i`, the generator of colony count (the sum
of constant-one tests) is `λ−μ|S|` provided the total mass is nonzero and `q` is a probability
measure. All coefficients and masses may be real in this algebraic identity.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, §§2.1, 2.3, 4.2.1. -/
theorem count_generator {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a μ lam σ : ℝ)
    (q : Measure ℝ) [IsProbabilityMeasure q] (hR : ∑ i ∈ S, x i ≠ 0) :
    ∑ i ∈ S, additiveGenerator a μ lam σ (∑ j ∈ S, x j) q (fun _ => 1) (x i) =
      lam - μ * S.card := by
  simp only [additiveGenerator, deriv_const', deriv_zero, Pi.zero_apply, mul_zero, add_zero,
    one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num, integral_const, measureReal_univ_eq_one,
    one_smul, zero_add, mul_one, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [hR] <;> ring

/-- For real coefficients, a nonnegative time `t`, a mass path `y` positive on `[0,t]`, any
real total-resource path `R`, measure `q` and terminal sampling factor `p`, the Feynman–Kac
spinal weight `p/y(t) · exp ∫₀ᵗ (G id)(y(s))/y(s) ds` is `p/y(t) · exp((a−μ)t)`.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, Theorem 3.4 and §4.2.1. -/
theorem spinal_weight (a μ lam σ p t : ℝ) (ht : 0 ≤ t) (q : Measure ℝ) (R y : ℝ → ℝ)
    (hy : ∀ s ∈ Set.Icc 0 t, 0 < y s) :
    p / y t * Real.exp (∫ s in 0..t, additiveGenerator a μ lam σ (R s) q id (y s) / y s) =
      p / y t * Real.exp ((a - μ) * t) := by
  have h (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      additiveGenerator a μ lam σ (R s) q id (y s) / y s = a - μ := by
    rw [Set.uIcc_of_le ht] at hs
    rw [additiveGenerator_id, mul_div_cancel_right₀ _ (hy s hs).ne']
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm t]

/-- In the finite, fission-only tree `T` with each split fraction in `(0,1)`, `leafSum T x f`
adds `f(address,mass)` over terminal colonies descending from initial mass `x`: at a leaf it is
`f [] x`, and at a split it adds the results for masses `θx` and `(1−θ)x` with address bits
`false` and `true` prefixed. The recursion is defined for every real `x` and real-valued test.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, §2.1; finite tree derived here. -/
noncomputable def leafSum : BinaryTree (Set.Ioo (0 : ℝ) 1) → ℝ → (List Bool → ℝ → ℝ) → ℝ
  | .nil, x, f => f [] x
  | .node θ l r, x, f => leafSum l (θ.val * x) (fun u => f (false :: u)) +
      leafSum r ((1 - θ.val) * x) (fun u => f (true :: u))

/-- On the same finite fission tree, `spinalMean T x f` evaluates `f` at a single terminal
address and its inherited mass, averaging the two daughter subtrees with probabilities `θ` and
`1−θ` at each split. It is defined for every real initial mass and real-valued test; the
resource-proportional sampling interpretation uses `x > 0` and `0 < θ < 1`.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, (2.4);
finite recursion derived here. -/
noncomputable def spinalMean : BinaryTree (Set.Ioo (0 : ℝ) 1) → ℝ → (List Bool → ℝ → ℝ) → ℝ
  | .nil, x, f => f [] x
  | .node θ l r, x, f => θ.val * spinalMean l (θ.val * x) (fun u => f (false :: u)) +
      (1 - θ.val) * spinalMean r ((1 - θ.val) * x) (fun u => f (true :: u))

/-- On every finite fission tree with strictly interior fractions, the sum of any real test
of the terminal address and mass equals the initial mass `x > 0` times its single-spine
mean after dividing the test by the terminal mass. There is no diffusion or death in this tree.
Sources: Finite conservative-fission identity derived here from the daughter rule (2.4) of
Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923; compare Corollary 2.2. -/
theorem finite_manyToOne (T : BinaryTree (Set.Ioo (0 : ℝ) 1)) (x : ℝ) (hx : 0 < x)
    (f : List Bool → ℝ → ℝ) : leafSum T x f = x * spinalMean T x (fun u y => f u y / y) := by
  induction T generalizing x f with
  | nil => simp [leafSum, spinalMean, hx.ne']
  | node θ l r ihl ihr =>
    simp only [leafSum, spinalMean]
    rw [ihl _ (mul_pos θ.property.1 hx), ihr _ (mul_pos (sub_pos.mpr θ.property.2) hx)]
    ring

private theorem spinalMean_div (T : BinaryTree (Set.Ioo (0 : ℝ) 1)) (x c : ℝ)
    (f : List Bool → ℝ → ℝ) :
    spinalMean T x (fun u y => f u y / c) = spinalMean T x f / c := by
  induction T generalizing x f with
  | nil => rfl
  | node θ l r ihl ihr =>
    simp only [spinalMean]
    rw [ihl _ (fun u => f (false :: u)), ihr _ (fun u => f (true :: u))]
    ring

/-- For positive initial mass `x`, a finite fission tree with all fractions strictly interior,
and any real test of terminal address and mass, the uniform leaf mean is `x` times the spinal
mean of the test divided by the product of terminal mass and the tree's number of leaves.
Sources: Finite version derived here from (2.4), (2.5) of Billiard, Medous & Smadi,
doi:10.1016/j.spa.2026.104923; no continuous-time change of law is asserted. -/
theorem finite_uniform (T : BinaryTree (Set.Ioo (0 : ℝ) 1)) (x : ℝ) (hx : 0 < x)
    (f : List Bool → ℝ → ℝ) :
    leafSum T x f / T.numLeaves = x * spinalMean T x (fun u y => f u y / (y * T.numLeaves)) := by
  simp only [← div_div]
  rw [spinalMean_div T x (T.numLeaves : ℝ) (fun u y => f u y / y), finite_manyToOne T x hx f]
  ring

open scoped NNReal ENNReal

/-- A colonial diffusion has positive growth `a`, death `μ`, fission intensity `λ`, noise `σ`
 and environmental loading `δ`, and a probability law of the first daughter's share `0 < θ < 1`.
The interior condition preserves strictly positive resources (and hence reciprocal spine weights).
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, introduction and §§2.1–2.2. -/
structure Dynamics where
  /-- Resource growth coefficient. -/
  growth : Set.Ioi (0 : ℝ)
  /-- Death intensity per unprotected colony. -/
  death : Set.Ioi (0 : ℝ)
  /-- Total fission intensity before extinction. -/
  fission : Set.Ioi (0 : ℝ)
  /-- Total multiplicative noise intensity. -/
  noise : Set.Ioi (0 : ℝ)
  /-- Loading of the shared environmental Brownian motion. -/
  environment : Set.Ioi (0 : ℝ)
  /-- Law of the share assigned to the first daughter at each split. -/
  share : ProbabilityMeasure (Set.Ioo (0 : ℝ) 1)

-- The flag distinguishes the spine. Each path includes the history of its ancestors before birth.
private abbrev Living := List (Bool × (ℝ≥0 → ℝ))
private abbrev PopulationHistory := ℝ≥0 → Measure ℝ

private noncomputable def flow (p : Dynamics) (s h : ℝ≥0) (L : Living)
    (B : Fin (L.length + 1) → C(ℝ≥0, ℝ)) : Living :=
  List.ofFn fun i : Fin L.length =>
    let c := L[i]
    let σ := p.noise.val
    let δ := p.environment.val
    let extra := if c.1 then σ ^ 2 else
      if L.any Prod.fst then σ ^ 2 * δ ^ 2 / (1 + δ ^ 2) else 0
    (c.1, fun v => if v < s then c.2 v else
      let u := min (v - s) h
      c.2 s * Real.exp ((p.growth.val + extra - σ ^ 2 / 2) * (u : ℝ) +
        σ / Real.sqrt (1 + δ ^ 2) * (B i.succ u + δ * B 0 u)))

private noncomputable def history (s : ℝ≥0) (old : PopulationHistory) (L : Living) :
    PopulationHistory := fun v =>
  if v < s then old v else (L.map fun c => Measure.dirac (c.2 v)).sum

private noncomputable def jump (p : Dynamics) (s : ℝ≥0) (L : Living)
    (k : Living → ℝ≥0∞) : ℝ≥0∞ :=
  let R := (L.map fun c => c.2 s).sum
  ∑ i : Fin L.length,
    let c := L[i]
    let replace := fun D : Living => L.take i.val ++ D ++ L.drop (i.val + 1)
    let die := if c.1 then 0 else ENNReal.ofReal p.death.val * k (replace [])
    let split := fun (θ : Set.Ioo (0 : ℝ) 1) =>
      let daughter := fun (z : ℝ) (v : ℝ≥0) => if v < s then c.2 v else z * c.2 s
      let choose := fun (left right : Bool) =>
        k (replace [(left, daughter θ.val), (right, daughter (1 - θ.val))])
      if c.1 then ENNReal.ofReal θ.val * choose true false +
        ENNReal.ofReal (1 - θ.val) * choose false true else choose false false
    die + ENNReal.ofReal (p.fission.val * c.2 s / R) * ∫⁻ θ, split θ ∂p.share.toMeasure

private noncomputable def eventTerm (p : Dynamics) (W : Measure C(ℝ≥0, ℝ))
    (pay : Living → PopulationHistory → ℝ≥0∞) :
    ℕ → ℝ≥0 → ℝ≥0 → Living → PopulationHistory → ℝ≥0∞
  | n, s, r, L, past =>
    let rate := (if L.isEmpty then 0 else p.fission.val) +
      p.death.val * (L.countP (fun c => !c.1) : ℝ)
    let survive := fun h : ℝ≥0 => ENNReal.ofReal (Real.exp (-rate * (h : ℝ)))
    let paths := Measure.pi fun _ : Fin (L.length + 1) => W
    match n with
    | 0 => survive r * ∫⁻ b, let A := flow p s r L b; pay A (history s past A) ∂paths
    | j + 1 => ∫⁻ v : ℝ in Set.Ioo 0 (r : ℝ),
        let h := v.toNNReal
        survive h * ∫⁻ b,
          let A := flow p s h L b
          jump p (s + h) A fun D => eventTerm p W pay j (s + h) (r - h) D (history s past A)
          ∂paths

/-- For dynamics `p`, time `t ≥ 0`, nonempty list `xs` of positive founder masses and Wiener
law `W` on continuous paths, this nonnegative path functional sums over exactly `n = 0,1,…`
events by `t`. With `spinal = false` it sums `f(ancestral path, population path, count)` over
living colonies (zero at extinction). With `spinal = true` it evaluates just the surviving mark,
initially chosen with probabilities `xᵢ/∑xⱼ`. The two laws are generated separately, not defined
by reweighting one another. Between jumps the holding survival is `exp(−h(λ+μk))` for nonempty
populations with `k` unmarked colonies. The flow is geometric Brownian motion with independent
private drivers and one shared driver, with extra relative drifts `σ²` for the mark and
`σ²δ²/(1+δ²)` for its companions. At a jump, death of an unmarked `i` has rate `μ`; fission of
`i` has rate `λxᵢ/R` and draws `θ` from `q`. Only a marked parent's daughters compete for the
mark, with probabilities `θ,1−θ`. Paths are stopped at `t`. The functional is defined by lower
integrals for any nonnegative extended-real payoff; its probabilistic interpretation uses a
measurable payoff. The empty list gives zero on either side.
Sources: Billiard, Medous & Smadi, doi:10.1016/j.spa.2026.104923, §§2.1–2.2, (1.1), (2.1)–(2.4);
first-jump expansion of these rules derived here. -/
noncomputable def pathPayoff (p : Dynamics) (W : Measure C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (xs : List (Set.Ioi (0 : ℝ))) (spinal : Bool)
    (f : (ℝ≥0 → ℝ) → (ℝ≥0 → Measure ℝ) → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  let start := fun (mark : Option ℕ) => List.ofFn fun i : Fin xs.length =>
    (decide (mark = some i.val), fun _ : ℝ≥0 => xs[i].val)
  let pay := fun (L : Living) (ν : PopulationHistory) =>
    (L.map fun c => if !spinal || c.1 then f c.2 ν L.length else 0).sum
  let run := fun mark => ∑' n, eventTerm p W pay n 0 t (start mark) (fun _ => 0)
  if spinal then ∑ i : Fin xs.length,
    ENNReal.ofReal (xs[i].val / (xs.map Subtype.val).sum) * run (some i.val)
  else run none

end Domains.Biology.ColonialBranching
