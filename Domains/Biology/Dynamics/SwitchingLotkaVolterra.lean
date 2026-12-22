/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Randomly switched Lotka–Volterra systems with a common equilibrium never converge

Two Lotka–Volterra predator–prey fields `F⁰, F¹` with positive coefficients and a common
equilibrium `(p, q)` are switched by a two-state continuous-time Markov chain. If the fields are
not collinear, the exit time from a small Euclidean ball around `(p, q)` has exponential moments
bounded by `C (1 + d(x, (p, q)) ^ (-θ))`, and from every initial condition other than `(p, q)`
both densities almost surely have `limsup = +∞` and `liminf = 0`.

## Main results

* `switching_prevents_convergence`: the exponential moment bound for the exit time and the
  almost sure oscillation of both densities.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements,
and the statement of `switching_prevents_convergence` is unchanged. The proof is derived here and
does not follow the source's argument; the joint measurability `hXmeas` of the process is not
used.

In the coordinates `u = log (x / p)`, `v = log (y / q)` the fields become
`(αᵢ (1 - eᵛ), βᵢ (eᵘ - 1))`, with first integrals `Gᵢ = βᵢ φ(u) + αᵢ φ(v)`, where
`φ(s) = eˢ - 1 - s`. The hypotheses identify the process, almost surely, with a deterministic
switched path driven by independent exponential holding times, whose law is computed from the
finite-dimensional distributions of the switching chain.

* Exit times. Near the equilibrium the flows are close to rotations. The expected logarithm of
  the norm of a product of linearized cycle maps grows linearly in the number of cycles, so
  `Gᵢ ^ (-θ / 2)` contracts in expectation over blocks of switches near the equilibrium. A
  supermartingale with time weights then bounds the exponential moments of the exit time.
* Oscillation. In each open quadrant the two fields have the same signs, so a path crosses the
  four half-axes cyclically, and a far point forces far crossings of all four half-axes. Switching
  at the axes multiplies `Gᵢ` by a fixed factor larger than `1`. Together with the exit-time bound,
  a trial argument at moderate energies shows that the path is almost surely unbounded.

## References

* A. Hening and E. Strickler, "On a Predator-Prey System with Random Switching that Never
  Converges to its Equilibrium", SIAM J. Math. Anal. 51 (2019), 3625–3640,
  https://doi.org/10.1137/18m1196042; arXiv:1710.01220v2,
  https://doi.org/10.48550/arXiv.1710.01220, §1, Theorem 1.2.
-/

@[expose] public section

namespace WantedExt.Biology.SwitchingLotkaVolterraWanted

open MeasureTheory Filter
open scoped BigOperators

/-- **Switched Lotka–Volterra parameters.** For each `i ∈ E = {0, 1}` (as `Fin 2`),
`aᵢ, bᵢ, cᵢ, dᵢ > 0` are the Lotka–Volterra coefficients and `kᵢ > 0` is the jump
rate out of state `i` of the switching chain. The two systems share the common
equilibrium `(c₀ / d₀, a₀ / b₀) = (c₁ / d₁, a₁ / b₁)`. -/
structure Params where
  /-- Prey growth rates. -/
  a : Fin 2 → ℝ
  /-- Predation rates. -/
  b : Fin 2 → ℝ
  /-- Predator death rates. -/
  c : Fin 2 → ℝ
  /-- Predator conversion rates. -/
  d : Fin 2 → ℝ
  /-- Jump rates of the switching chain. -/
  k : Fin 2 → ℝ
  /-- Prey growth rates are positive. -/
  a_pos : ∀ i, 0 < a i
  /-- Predation rates are positive. -/
  b_pos : ∀ i, 0 < b i
  /-- Predator death rates are positive. -/
  c_pos : ∀ i, 0 < c i
  /-- Predator conversion rates are positive. -/
  d_pos : ∀ i, 0 < d i
  /-- Jump rates are positive. -/
  k_pos : ∀ i, 0 < k i
  /-- The two systems share a common equilibrium. -/
  common : c 0 / d 0 = c 1 / d 1 ∧ a 0 / b 0 = a 1 / b 1

namespace Params

/-- **Lotka–Volterra vector field.**
`Fⁱ(x, y) = (x (aᵢ - bᵢ y), y (-cᵢ + dᵢ x))`. -/
def field (p : Params) (i : Fin 2) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (p.a i - p.b i * z.2), z.2 * (-p.c i + p.d i * z.1))

/-- **Common equilibrium.** `(p, q) = (c₀ / d₀, a₀ / b₀)`, which equals
`(c₁ / d₁, a₁ / b₁)` by `common`. -/
noncomputable def equilibrium (p : Params) : ℝ × ℝ :=
  (p.c 0 / p.d 0, p.a 0 / p.b 0)

/-- **Stationary distribution of the switching chain.**
`π₀ = k₁ / (k₀ + k₁)` and `π₁ = k₀ / (k₀ + k₁)`. -/
noncomputable def statDist (p : Params) (j : Fin 2) : ℝ :=
  if j = 0 then p.k 1 / (p.k 0 + p.k 1) else p.k 0 / (p.k 0 + p.k 1)

/-- **Transition probabilities of the switching chain.** For the two-state chain
jumping `0 → 1` at rate `k₀` and `1 → 0` at rate `k₁`, with `s = k₀ + k₁`,
`Pᵢⱼ(t) = πⱼ + (δᵢⱼ - πⱼ) e ^ (-s t)`. -/
noncomputable def transProb (p : Params) (i j : Fin 2) (t : ℝ) : ℝ :=
  p.statDist j + ((if i = j then (1 : ℝ) else 0) - p.statDist j) *
    Real.exp (-(p.k 0 + p.k 1) * t)

/-- **Euclidean distance on the plane.** The norm on `ℝ × ℝ` is the maximum of
the coordinate norms, not the Euclidean norm used by the source, so the
Euclidean distance `d(z, w) = √((z₁ - w₁)² + (z₂ - w₂)²)` is defined explicitly
and used in both `exitTime` and the expectation bound. -/
noncomputable def euclidDist (z w : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

/-- **Exit time from the `ε`-ball.** `τ^ε = inf {t ≥ 0 : d(Xₜ, (p, q)) ≥ ε}`
with `d` the Euclidean distance, as an extended nonnegative real (`∞` if the
path never exits). -/
noncomputable def exitTime {Ω : Type} (p : Params) (X : Ω → ℝ → ℝ × ℝ)
    (ε : ℝ) (ω : Ω) : ENNReal :=
  sInf {r : ENNReal | ∃ t : ℝ, 0 ≤ t ∧ (t.toNNReal : ENNReal) = r ∧
    ε ≤ euclidDist (X ω t) p.equilibrium}

end Params

end WantedExt.Biology.SwitchingLotkaVolterraWanted

end

namespace WantedExt.Biology.SwitchingLotkaVolterraWanted

section A1

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
/-! ## Exponential law -/

/-- Density of the exponential law with rate `k`. -/
noncomputable def expDens (k : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Ici (0 : ℝ)).indicator (fun x => k * Real.exp (-(k * x))) x)

lemma measurable_expDens (k : ℝ) : Measurable (expDens k) := by
  unfold expDens
  apply ENNReal.measurable_ofReal.comp
  exact (Measurable.indicator (by fun_prop) measurableSet_Ici)

/-- Exponential law with rate `k`. -/
noncomputable def expDist (k : ℝ) : Measure ℝ := volume.withDensity (expDens k)

lemma lintegral_expDist {k : ℝ} (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂expDist k = ∫⁻ x in Ici 0, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x := by
  rw [expDist, lintegral_withDensity_eq_lintegral_mul _ (measurable_expDens k) hF,
    ← lintegral_indicator measurableSet_Ici]
  congr 1
  ext x
  by_cases hx : x ∈ Ici (0 : ℝ)
  · simp [expDens, hx]
  · simp [expDens, hx]

/-- The exponential tail. -/
lemma lintegral_Ioi_exp {k t : ℝ} (hk : 0 < k) :
    ∫⁻ x in Ioi t, ENNReal.ofReal (k * Real.exp (-(k * x))) = ENNReal.ofReal (Real.exp (-(k *
        t))) := by
  have hint : IntegrableOn (fun x => k * Real.exp (-(k * x))) (Ioi t) := by
    have h := (exp_neg_integrableOn_Ioi t hk).const_mul k
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    simp [neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    have hderiv : ∀ x ∈ Ici t, HasDerivAt (fun x => -Real.exp (-(k * x))) (k * Real.exp (-(k * x)))
        x := by
      intro x _
      have h1 : HasDerivAt (fun x => -(k * x)) (-k) x := by
        have := (hasDerivAt_id x).const_mul (-k)
        convert this using 1
        · ext y; simp
        · simp
      have := (h1.exp).neg
      convert this using 1
      ring
    have hlim : Tendsto (fun x => -Real.exp (-(k * x))) atTop (nhds 0) := by
      have : Tendsto (fun x => -(k * x)) atTop atBot := by
        apply tendsto_neg_atTop_atBot.comp
        exact tendsto_id.const_mul_atTop hk
      simpa using (Real.tendsto_exp_atBot.comp this).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
    ring
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma isProbabilityMeasure_expDist {k : ℝ} (hk : 0 < k) : IsProbabilityMeasure (expDist k) := by
  constructor
  have := lintegral_expDist (k := k) (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at this
  rw [this, ← setLIntegral_congr Ioi_ae_eq_Ici]
  have h1 := lintegral_Ioi_exp (t := 0) hk
  simp only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h1
  exact h1

/-- Memorylessness. -/
lemma lintegral_expDist_shift {k t : ℝ} (ht : 0 ≤ t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, (Ioi t).indicator (fun x => F (x - t)) x ∂expDist k =
      ENNReal.ofReal (Real.exp (-(k * t))) * ∫⁻ x, F x ∂expDist k := by
  have hm : Measurable (fun x => F (x - t)) := hF.comp (measurable_id.sub_const t)
  rw [lintegral_expDist _ (hm.indicator measurableSet_Ioi), lintegral_expDist _ hF]
  have e1 : ∫⁻ x in Ici 0, ENNReal.ofReal (k * Real.exp (-(k * x))) *
      (Ioi t).indicator (fun x => F (x - t)) x =
      ∫⁻ x, (Ioi t).indicator (fun x => ENNReal.ofReal (k * Real.exp (-(k * x))) * F (x - t)) x :=
          by
    rw [← lintegral_indicator measurableSet_Ici]
    congr 1
    ext x
    by_cases hxt : t < x
    · have h0 : x ∈ Ici (0 : ℝ) := le_of_lt (lt_of_le_of_lt ht hxt)
      simp [Set.indicator_of_mem h0, Set.indicator_of_mem (show x ∈ Ioi t from hxt)]
    · simp [Set.indicator_of_notMem (show x ∉ Ioi t from hxt)]
  have e2 : ∫⁻ x, (Ioi t).indicator (fun x => ENNReal.ofReal (k * Real.exp (-(k * x))) * F (x - t))
      x =
      ∫⁻ y, (Ioi 0).indicator (fun y => ENNReal.ofReal (k * Real.exp (-(k * (y + t)))) * F y) y :=
          by
    rw [← lintegral_add_right_eq_self _ t]
    congr 1
    ext y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (show y + t ∈ Ioi t by simp; linarith), Set.indicator_of_mem (show y
        ∈ Ioi 0 from hy)]
      simp
    · rw [Set.indicator_of_notMem (show y + t ∉ Ioi t by simp; linarith),
        Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
  have e3 : ∫⁻ y, (Ioi 0).indicator (fun y => ENNReal.ofReal (k * Real.exp (-(k * (y + t)))) * F y)
      y =
      ENNReal.ofReal (Real.exp (-(k * t))) *
        ∫⁻ y in Ioi 0, ENNReal.ofReal (k * Real.exp (-(k * y))) * F y := by
    rw [lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul']
    · congr 1
      ext y
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2
      rw [show -(k * (y + t)) = -(k * t) + -(k * y) by ring, Real.exp_add]
      ring
    · exact ENNReal.ofReal_ne_top
  rw [e1, e2, e3, setLIntegral_congr Ioi_ae_eq_Ici]

/-- Exponential law, made a probability measure also for a nonpositive rate. -/
noncomputable def expLaw (k : ℝ) : Measure ℝ := if 0 < k then expDist k else Measure.dirac 1

instance (k : ℝ) : IsProbabilityMeasure (expLaw k) := by
  unfold expLaw
  split_ifs with hk
  · exact isProbabilityMeasure_expDist hk
  · infer_instance

lemma expLaw_of_pos {k : ℝ} (hk : 0 < k) : expLaw k = expDist k := by simp [expLaw, hk]

/-! ## Holding-time sequences -/

/-- State during the `n`-th holding period (from `0`), starting from `i`. -/
def st (i : Fin 2) (n : ℕ) : Fin 2 := i + ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩

@[simp] lemma st_zero (i : Fin 2) : st i 0 = i := by
  ext; simp [st]

lemma st_succ (i : Fin 2) (n : ℕ) : st i (n + 1) = st (i + 1) n := by
  unfold st
  ext
  simp only [Fin.val_add, Fin.val_one]
  omega

/-- Law of the holding-time sequence from state `i`. -/
noncomputable def refMeasure (k : Fin 2 → ℝ) (i : Fin 2) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun n => expLaw (k (st i n)))

instance (k : Fin 2 → ℝ) (i : Fin 2) : IsProbabilityMeasure (refMeasure k i) := by
  unfold refMeasure; infer_instance

/-- Prepend a value to a sequence. -/
def cons (x : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => g n

@[simp] lemma cons_zero (x : ℝ) (g : ℕ → ℝ) : cons x g 0 = x := rfl
@[simp] lemma cons_succ (x : ℝ) (g : ℕ → ℝ) (n : ℕ) : cons x g (n + 1) = g n := rfl

/-- Drop the first value of a sequence. -/
def tail (h : ℕ → ℝ) : ℕ → ℝ := fun n => h (n + 1)

@[simp] lemma tail_cons (x : ℝ) (g : ℕ → ℝ) : tail (cons x g) = g := rfl
@[simp] lemma cons_tail (h : ℕ → ℝ) : cons (h 0) (tail h) = h := by
  funext n; cases n <;> rfl

lemma measurable_cons : Measurable (fun p : ℝ × (ℕ → ℝ) => cons p.1 p.2) := by
  rw [measurable_pi_iff]
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

lemma measurable_tail : Measurable tail := by
  rw [measurable_pi_iff]; intro n; exact measurable_pi_apply (n + 1)

lemma prod_zero_succ {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    ∏ n ∈ s, f n = (if 0 ∈ s then f 0 else 1) *
      ∏ m ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), f (m + 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (· = 0)]
  congr 1
  · split_ifs with h0
    · rw [Finset.filter_eq']
      simp [h0]
    · rw [Finset.filter_eq']
      simp [h0]
  · rw [show ∏ m ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), f (m + 1) =
        ∏ n ∈ (s.preimage Nat.succ (Nat.succ_injective.injOn)).map ⟨Nat.succ, Nat.succ_injective⟩, f
            n
        by rw [Finset.prod_map]; rfl]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hn, hn0⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      exact ⟨m, hn, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hm, Nat.succ_ne_zero m⟩

lemma refMeasure_eq_map_cons (k : Fin 2 → ℝ) (i : Fin 2) :
    refMeasure k i = ((expLaw (k i)).prod (refMeasure k (i + 1))).map (fun p => cons p.1 p.2) := by
  symm
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply measurable_cons (MeasurableSet.pi (Finset.countable_toSet s) fun n _ => ht
      n)]
  have hpre : (fun p : ℝ × (ℕ → ℝ) => cons p.1 p.2) ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else univ) ×ˢ
        Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn))) (fun m => t (m + 1)) := by
    ext ⟨x, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun m hm => h (m + 1) hm⟩
      split_ifs with h0
      · exact h 0 h0
      · exact Set.mem_univ _
    · rintro ⟨h0, hs⟩ n hn
      cases n with
      | zero => simpa [hn] using h0
      | succ m => exact hs m hn
  rw [hpre, Measure.prod_prod, refMeasure,
    Measure.infinitePi_pi _ (fun m _ => ht (m + 1)), prod_zero_succ s]
  congr 1
  · split_ifs <;> simp
  · apply Finset.prod_congr rfl
    intro m _
    rw [st_succ]

lemma refMeasure_map_split (k : Fin 2 → ℝ) (i : Fin 2) :
    (refMeasure k i).map (fun h => (h 0, tail h)) = (expLaw (k i)).prod (refMeasure k (i + 1)) := by
  conv_lhs => rw [refMeasure_eq_map_cons]
  rw [Measure.map_map ((measurable_pi_apply 0).prodMk measurable_tail) measurable_cons]
  convert Measure.map_id
  funext p
  simp

lemma lintegral_refMeasure (k : Fin 2 → ℝ) (i : Fin 2) (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F h ∂refMeasure k i = ∫⁻ x, ∫⁻ g, F (cons x g) ∂refMeasure k (i + 1) ∂expLaw (k i) := by
  conv_lhs => rw [refMeasure_eq_map_cons]
  rw [lintegral_map hF measurable_cons,
    lintegral_prod (fun p => F (cons p.1 p.2)) (hF.comp measurable_cons).aemeasurable]

/-! ## Jump times, counting, residual sequence -/

/-- Jump times: `jt h n = h 0 + ⋯ + h (n - 1)`. -/
noncomputable def jt (h : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ Finset.range n, h m

@[simp] lemma jt_zero (h : ℕ → ℝ) : jt h 0 = 0 := by simp [jt]

lemma jt_succ (h : ℕ → ℝ) (n : ℕ) : jt h (n + 1) = jt h n + h n := by
  simp [jt, Finset.sum_range_succ]

lemma jt_cons_succ (x : ℝ) (g : ℕ → ℝ) (n : ℕ) : jt (cons x g) (n + 1) = x + jt g n := by
  induction n with
  | zero => simp [jt_succ]
  | succ n ih => rw [jt_succ, ih, jt_succ]; simp; ring

lemma jt_succ' (h : ℕ → ℝ) (n : ℕ) : jt h (n + 1) = h 0 + jt (tail h) n := by
  conv_lhs => rw [← cons_tail h]
  rw [jt_cons_succ]

@[fun_prop] lemma measurable_jt (n : ℕ) : Measurable (fun h : ℕ → ℝ => jt h n) := by
  unfold jt
  exact Finset.measurable_sum _ fun m _ => measurable_pi_apply m

/-- Good sequences: positive terms, unbounded partial sums. -/
def Good : Set (ℕ → ℝ) := {h | (∀ n, 0 < h n) ∧ ∀ t : ℝ, ∃ n, t < jt h n}

lemma measurableSet_Good : MeasurableSet Good := by
  have h1 : MeasurableSet {h : ℕ → ℝ | ∀ n, 0 < h n} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_pi_apply n)
  have h2 : MeasurableSet {h : ℕ → ℝ | ∀ t : ℝ, ∃ n, t < jt h n} := by
    have : {h : ℕ → ℝ | ∀ t : ℝ, ∃ n, t < jt h n} = ⋂ N : ℕ, ⋃ n : ℕ, {h | (N : ℝ) < jt h n} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro H N; exact H N
      · intro H t
        obtain ⟨N, hN⟩ := exists_nat_gt t
        obtain ⟨n, hn⟩ := H N
        exact ⟨n, hN.trans hn⟩
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_jt n)
  exact h1.inter h2

lemma jt_strictMono {h : ℕ → ℝ} (hg : h ∈ Good) : StrictMono (jt h) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [jt_succ]
  linarith [hg.1 n]

lemma jt_nonneg {h : ℕ → ℝ} (hg : h ∈ Good) (n : ℕ) : 0 ≤ jt h n := by
  rw [← jt_zero h]; exact (jt_strictMono hg).monotone (Nat.zero_le n)

lemma good_iff_cons (x : ℝ) (g : ℕ → ℝ) : cons x g ∈ Good ↔ 0 < x ∧ g ∈ Good := by
  constructor
  · rintro ⟨hpos, hunb⟩
    refine ⟨hpos 0, fun n => hpos (n + 1), fun t => ?_⟩
    obtain ⟨n, hn⟩ := hunb (t + x)
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      have : 0 < x := hpos 0
      simp at hn ⊢
      linarith
    | succ n => exact ⟨n, by rw [jt_cons_succ] at hn; linarith⟩
  · rintro ⟨hx, hpos, hunb⟩
    refine ⟨fun n => ?_, fun t => ?_⟩
    · cases n with
      | zero => exact hx
      | succ n => exact hpos n
    · obtain ⟨n, hn⟩ := hunb t
      exact ⟨n + 1, by rw [jt_cons_succ]; linarith⟩

lemma good_iff_tail (h : ℕ → ℝ) : h ∈ Good ↔ 0 < h 0 ∧ tail h ∈ Good := by
  conv_lhs => rw [← cons_tail h]
  exact good_iff_cons _ _

/-- Number of jumps in `[0, t]`. -/
noncomputable def cnt (h : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical exact if hex : ∃ n, t < jt h (n + 1) then Nat.find hex else 0

lemma cnt_eq_iff {h : ℕ → ℝ} (hg : h ∈ Good) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    cnt h t = m ↔ jt h m ≤ t ∧ t < jt h (m + 1) := by
  classical
  have hex : ∃ n, t < jt h (n + 1) := by
    obtain ⟨n, hn⟩ := hg.2 t
    exact ⟨n, hn.trans ((jt_strictMono hg) (Nat.lt_succ_self n))⟩
  have hmono := (jt_strictMono hg).monotone
  unfold cnt
  rw [dite_eq_left hex, Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    cases m with
    | zero => simpa using ht
    | succ m => exact not_lt.1 (h2 m (Nat.lt_succ_self m))
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun n hn => not_lt.2 ((hmono (Nat.succ_le_of_lt hn)).trans h1)⟩

lemma jt_cnt_le {h : ℕ → ℝ} (hg : h ∈ Good) {t : ℝ} (ht : 0 ≤ t) : jt h (cnt h t) ≤ t :=
  ((cnt_eq_iff hg ht _).1 rfl).1

lemma lt_jt_cnt {h : ℕ → ℝ} (hg : h ∈ Good) {t : ℝ} (ht : 0 ≤ t) : t < jt h (cnt h t + 1) :=
  ((cnt_eq_iff hg ht _).1 rfl).2

lemma measurableSet_cnt_eq (m : ℕ) : MeasurableSet {p : (ℕ → ℝ) × ℝ | cnt p.1 p.2 = m} := by
  classical
  have hmeas : ∀ n, MeasurableSet {p : (ℕ → ℝ) × ℝ | p.2 < jt p.1 (n + 1)} := fun n =>
    measurableSet_lt measurable_snd ((measurable_jt (n + 1)).comp measurable_fst)
  have : {p : (ℕ → ℝ) × ℝ | cnt p.1 p.2 = m} =
      ({p | ∃ n, p.2 < jt p.1 (n + 1)} ∩ ({p | p.2 < jt p.1 (m + 1)} ∩
        ⋂ n ∈ Finset.range m, {p | ¬ p.2 < jt p.1 (n + 1)})) ∪
      ({p | ¬ ∃ n, p.2 < jt p.1 (n + 1)} ∩ {_p | m = 0}) := by
    ext ⟨h, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range]
    unfold cnt
    split_ifs with hex
    · rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨hex, h1, h2⟩
      · rintro (⟨_, h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨h1, h2⟩
        · exact absurd hex h1
    · constructor
      · rintro rfl; exact Or.inr ⟨hex, rfl⟩
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact absurd h1 hex
        · exact h2.symm
  rw [this]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (MeasurableSet.inter (hmeas m) ?_)
    · simp only [Set.ofPred_exists]; exact MeasurableSet.iUnion hmeas
    · exact Finset.measurableSet_biInter _ fun n _ => (hmeas n).compl
  · refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    exact (show MeasurableSet {p : (ℕ → ℝ) × ℝ | ∃ n, p.2 < jt p.1 (n + 1)} by
      simp only [Set.ofPred_exists]; exact MeasurableSet.iUnion hmeas).compl

lemma measurable_cnt : Measurable (fun p : (ℕ → ℝ) × ℝ => cnt p.1 p.2) :=
  measurable_to_countable' fun m => measurableSet_cnt_eq m

lemma measurable_of_cnt {β : Type*} [MeasurableSpace β] (F : ℕ → (ℕ → ℝ) × ℝ → β)
    (hF : ∀ n, Measurable (F n)) : Measurable (fun p : (ℕ → ℝ) × ℝ => F (cnt p.1 p.2) p) := by
  have : Measurable fun q : ((ℕ → ℝ) × ℝ) × ℕ => F q.2 q.1 :=
    measurable_from_prod_countable_left fun n => hF n
  exact this.comp (measurable_id.prodMk measurable_cnt)

/-- Shifted sequence. -/
def shiftSeq (h : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := fun l => h (N + l)

lemma jt_shiftSeq (h : ℕ → ℝ) (N n : ℕ) : jt (shiftSeq h N) n = jt h (N + n) - jt h N := by
  induction n with
  | zero => simp
  | succ n ih => rw [jt_succ, ih, ← add_assoc, jt_succ]; simp [shiftSeq]; ring

/-- Residual holding-time sequence at time `t`. -/
noncomputable def res (h : ℕ → ℝ) (t : ℝ) : ℕ → ℝ :=
  cons (jt h (cnt h t + 1) - t) (shiftSeq h (cnt h t + 1))

lemma jt_res_succ (h : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    jt (res h t) (n + 1) = jt h (cnt h t + 1 + n) - t := by
  rw [res, jt_cons_succ, jt_shiftSeq]; ring

lemma res_good {h : ℕ → ℝ} (hg : h ∈ Good) {t : ℝ} (ht : 0 ≤ t) : res h t ∈ Good := by
  rw [res, good_iff_cons]
  refine ⟨by linarith [lt_jt_cnt hg ht], fun n => hg.1 _, fun s => ?_⟩
  obtain ⟨n, hn⟩ := hg.2 (s + jt h (cnt h t + 1))
  refine ⟨n, ?_⟩
  rw [jt_shiftSeq]
  have hmono := (jt_strictMono hg).monotone
  have : jt h n ≤ jt h (cnt h t + 1 + n) := hmono (by omega)
  linarith

lemma measurable_res : Measurable (fun p : (ℕ → ℝ) × ℝ => res p.1 p.2) := by
  rw [measurable_pi_iff]
  intro l
  cases l with
  | zero =>
    simp only [res, cons_zero]
    exact measurable_of_cnt (fun n p => jt p.1 (n + 1) - p.2)
      (fun n => ((measurable_jt (n + 1)).comp measurable_fst).sub measurable_snd)
  | succ l =>
    simp only [res, cons_succ, shiftSeq]
    exact measurable_of_cnt (fun n p => p.1 (n + 1 + l))
      (fun n => (measurable_pi_apply _).comp measurable_fst)

/-- First step, no jump before `t`. -/
lemma cnt_res_of_lt {h : ℕ → ℝ} (hg : h ∈ Good) {t : ℝ} (ht : 0 ≤ t) (h0 : t < h 0) :
    cnt h t = 0 ∧ res h t = cons (h 0 - t) (tail h) := by
  have hc : cnt h t = 0 := (cnt_eq_iff hg ht 0).2 ⟨by simpa using ht, by simpa [jt_succ] using h0⟩
  refine ⟨hc, ?_⟩
  rw [res, hc]
  congr 1
  · simp [jt_succ]
  · funext l; simp [shiftSeq, tail, add_comm]

/-- First step, a jump at `h 0 ≤ t`. -/
lemma cnt_res_of_le {h : ℕ → ℝ} (hg : h ∈ Good) {t : ℝ} (h0 : h 0 ≤ t) :
    cnt h t = cnt (tail h) (t - h 0) + 1 ∧ res h t = res (tail h) (t - h 0) := by
  have hgt := ((good_iff_tail h).1 hg).2
  have ht' : 0 ≤ t - h 0 := by linarith
  have ht : 0 ≤ t := le_trans (hg.1 0).le h0
  set c := cnt (tail h) (t - h 0) with hcdef
  have hc : cnt h t = c + 1 := by
    rw [cnt_eq_iff hg ht, jt_succ', jt_succ']
    have h1 := jt_cnt_le hgt ht'
    have h2 := lt_jt_cnt hgt ht'
    rw [← hcdef] at h1 h2
    constructor <;> linarith
  refine ⟨hc, ?_⟩
  rw [res, res, hc, ← hcdef, jt_succ']
  congr 1
  · ring
  · funext l; simp only [shiftSeq, tail]; congr 1; omega

/-- Counting after a fixed time. -/
lemma cnt_add {h : ℕ → ℝ} (hg : h ∈ Good) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    cnt h (t + u) = cnt h t + cnt (res h t) u := by
  have hr := res_good hg ht
  set c := cnt h t
  set d := cnt (res h t) u with hd
  rw [cnt_eq_iff hg (by linarith)]
  have h1 := jt_cnt_le hr hu
  have h2 := lt_jt_cnt hr hu
  rw [← hd] at h1 h2
  rw [jt_res_succ] at h2
  constructor
  · rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, add_zero]; linarith [jt_cnt_le hg ht]
    · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h0)
      rw [he, jt_res_succ] at h1
      rw [he, show c + e.succ = c + 1 + e by omega]
      linarith
  · rw [show c + d + 1 = c + 1 + d by omega]; linarith

lemma res_add {h : ℕ → ℝ} (hg : h ∈ Good) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    res h (t + u) = res (res h t) u := by
  have hr := res_good hg ht
  have hc := cnt_add hg ht hu
  change cons (jt h (cnt h (t + u) + 1) - (t + u)) (shiftSeq h (cnt h (t + u) + 1)) =
    cons (jt (res h t) (cnt (res h t) u + 1) - u) (shiftSeq (res h t) (cnt (res h t) u + 1))
  rw [hc, jt_res_succ]
  congr 1
  · rw [show cnt h t + cnt (res h t) u + 1 = cnt h t + 1 + cnt (res h t) u by omega]; ring
  · funext l
    simp only [shiftSeq]
    generalize cnt (res h t) u = d
    rw [show d + 1 + l = (d + l) + 1 by omega]
    change _ = shiftSeq h (cnt h t + 1) (d + l)
    simp only [shiftSeq]
    congr 1; omega

/-- The two-state chain driven by `h`, started in `i`. -/
noncomputable def chain (i : Fin 2) (h : ℕ → ℝ) (t : ℝ) : Fin 2 := st i (cnt h t)

lemma st_add (i : Fin 2) (a b : ℕ) : st i (a + b) = st (st i a) b := by
  unfold st; ext; simp only [Fin.val_add]; omega

lemma chain_add {i : Fin 2} {h : ℕ → ℝ} (hg : h ∈ Good) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    chain i h (t + u) = chain (chain i h t) (res h t) u := by
  simp only [chain, cnt_add hg ht hu, st_add]

/-! ## Good sequences have full measure -/

lemma expDist_Iic_zero (k : ℝ) : expDist k (Iic 0) = 0 := by
  have h := lintegral_expDist (k := k) ((Iic (0 : ℝ)).indicator 1) (measurable_one.indicator
      measurableSet_Iic)
  rw [lintegral_indicator_one measurableSet_Iic] at h
  rw [h, ← setLIntegral_congr Ioi_ae_eq_Ici]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun x hx => by
    simp [Set.indicator_of_notMem (show x ∉ Iic (0 : ℝ) by simpa using hx)])]
  simp

lemma expLaw_Iic_zero {k : ℝ} (hk : 0 < k) : expLaw k (Iic 0) = 0 := by
  rw [expLaw_of_pos hk, expDist_Iic_zero]

lemma lintegral_exp_neg_expLaw {k : ℝ} (hk : 0 < k) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂expLaw k = ENNReal.ofReal (k / (k + 1)) := by
  rw [expLaw_of_pos hk, lintegral_expDist _ (by fun_prop), ← setLIntegral_congr Ioi_ae_eq_Ici]
  have : ∀ x : ℝ, ENNReal.ofReal (k * Real.exp (-(k * x))) * ENNReal.ofReal (Real.exp (-x)) =
      ENNReal.ofReal (k / (k + 1)) * ENNReal.ofReal ((k + 1) * Real.exp (-((k + 1) * x))) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -((k + 1) * x) = -(k * x) + -x by ring, Real.exp_add]
    field_simp
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioi_exp (t := 0) (by linarith)]
  simp

/-- The ratio bounding the Laplace transform of a holding time. -/
noncomputable def qRate (k : Fin 2 → ℝ) : ℝ := max (k 0 / (k 0 + 1)) (k 1 / (k 1 + 1))

lemma qRate_lt_one {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) : qRate k < 1 := by
  unfold qRate
  apply max_lt
  · rw [div_lt_one (by linarith [hk 0])]; linarith
  · rw [div_lt_one (by linarith [hk 1])]; linarith

lemma qRate_nonneg {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) : 0 ≤ qRate k :=
  le_max_of_le_left (div_nonneg (hk 0).le (by linarith [hk 0]))

lemma le_qRate {k : Fin 2 → ℝ} (j : Fin 2) : k j / (k j + 1) ≤ qRate k := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma lintegral_exp_neg_jt {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (n : ℕ) (i : Fin 2) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (-jt h n)) ∂refMeasure k i ≤ ENNReal.ofReal (qRate k ^ n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [lintegral_refMeasure k i _ (by fun_prop)]
    have hpt : ∀ x g, ENNReal.ofReal (Real.exp (-jt (cons x g) (n + 1))) =
        ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp (-jt g n)) := by
      intro x g
      rw [jt_cons_succ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [hpt]
    calc ∫⁻ x, ∫⁻ g, ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp (-jt g n))
          ∂refMeasure k (i + 1) ∂expLaw (k i)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) *
            ∫⁻ g, ENNReal.ofReal (Real.exp (-jt g n)) ∂refMeasure k (i + 1) ∂expLaw (k i) := by
          congr 1; funext x; rw [lintegral_const_mul _ (by fun_prop)]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (qRate k ^ n) ∂expLaw (k i) := by
          gcongr with x; exact ih (i + 1)
      _ = ENNReal.ofReal (k i / (k i + 1)) * ENNReal.ofReal (qRate k ^ n) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_neg_expLaw (hk i)]
      _ ≤ ENNReal.ofReal (qRate k) * ENNReal.ofReal (qRate k ^ n) := by
          gcongr; exact le_qRate i
      _ = ENNReal.ofReal (qRate k ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (qRate_nonneg hk), pow_succ, mul_comm]

lemma refMeasure_bdd_null {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) (N : ℝ) :
    refMeasure k i {h | ∀ n, jt h n ≤ N} = 0 := by
  apply le_antisymm _ (zero_le)
  have hb : ∀ n, refMeasure k i {h | ∀ n, jt h n ≤ N} ≤
      ENNReal.ofReal (Real.exp N * qRate k ^ n) := by
    intro n
    calc refMeasure k i {h | ∀ n, jt h n ≤ N}
        ≤ ∫⁻ h, ENNReal.ofReal (Real.exp N) * ENNReal.ofReal (Real.exp (-jt h n)) ∂refMeasure k i :=
            by
          rw [← lintegral_indicator_one₀ (by
            simp only [Set.ofPred_forall]
            exact (MeasurableSet.iInter fun n => measurableSet_le (measurable_jt n)
              measurable_const).nullMeasurableSet)]
          apply lintegral_mono
          intro h
          by_cases hh : h ∈ {h : ℕ → ℝ | ∀ n, jt h n ≤ N}
          · change (Set.indicator _ 1 h) ≤ ENNReal.ofReal (Real.exp N) * ENNReal.ofReal (Real.exp
              (-jt h n))
            rw [Set.indicator_of_mem hh, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.exp_add]
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.one_le_exp_iff]
            linarith [hh n]
          · rw [Set.indicator_of_notMem hh]; exact zero_le
      _ ≤ ENNReal.ofReal (Real.exp N) * ENNReal.ofReal (qRate k ^ n) := by
          rw [lintegral_const_mul _ (by fun_prop)]
          gcongr
          exact lintegral_exp_neg_jt hk n i
      _ = ENNReal.ofReal (Real.exp N * qRate k ^ n) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have ht : Tendsto (fun n => ENNReal.ofReal (Real.exp N * qRate k ^ n)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (qRate_nonneg hk) (qRate_lt_one
        hk)).const_mul
      (Real.exp N)
  exact ge_of_tendsto' ht hb

lemma refMeasure_good_compl {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) :
    refMeasure k i Goodᶜ = 0 := by
  have hsub : Goodᶜ ⊆ (⋃ n, {h : ℕ → ℝ | h n ≤ 0}) ∪ ⋃ N : ℕ, {h | ∀ n, jt h n ≤ N} := by
    intro h hh
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_exists,
      not_lt] at hh
    rcases hh with ⟨n, hn⟩ | ⟨t, ht⟩
    · exact Or.inl (Set.mem_iUnion.2 ⟨n, hn⟩)
    · obtain ⟨N, hN⟩ := exists_nat_ge t
      exact Or.inr (Set.mem_iUnion.2 ⟨N, fun n => (ht n).trans hN⟩)
  apply measure_mono_null hsub
  apply measure_union_null
  · apply measure_iUnion_null
    intro n
    have := (measurePreserving_eval_infinitePi (fun n => expLaw (k (st i n))) n).measure_preimage
      (s := Iic 0) measurableSet_Iic.nullMeasurableSet
    rw [refMeasure]
    convert this.trans (expLaw_Iic_zero (hk _)) using 1
    rfl
  · exact measure_iUnion_null fun N => refMeasure_bdd_null hk i N

lemma ae_good {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) : ∀ᵐ h ∂refMeasure k i, h ∈ Good :=
  measure_eq_zero_iff_ae_notMem.1 (refMeasure_good_compl hk i) |>.mono fun h hh => by simpa using hh

/-! ## First-step decomposition and the Markov property at a fixed time -/

lemma refMeasure_apply_split (k : Fin 2 → ℝ) (i : Fin 2) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    refMeasure k i S = ∫⁻ x, refMeasure k (i + 1) {g | cons x g ∈ S} ∂expLaw (k i) := by
  conv_lhs => rw [refMeasure_eq_map_cons]
  rw [Measure.map_apply measurable_cons hS, Measure.prod_apply (measurable_cons hS)]
  rfl

lemma ae_pos_expLaw {k : ℝ} (hk : 0 < k) : ∀ᵐ x ∂expLaw k, 0 < x := by
  have := measure_eq_zero_iff_ae_notMem.1 (expLaw_Iic_zero hk)
  exact this.mono fun x hx => by simpa using hx

lemma measurableSet_cnt_res (t : ℝ) (m : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet {h : ℕ → ℝ | cnt h t = m ∧ res h t ∈ A} := by
  have h1 : Measurable fun h : ℕ → ℝ => (h, t) := measurable_id.prodMk measurable_const
  exact (h1 (measurableSet_cnt_eq m)).inter (h1 (measurable_res hA))

lemma measurable_section_cnt_res (t : ℝ) (m : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (ν : Measure (ℕ → ℝ)) [SFinite ν] :
    Measurable fun x : ℝ => ν {g | cnt g (t - x) = m ∧ res g (t - x) ∈ A} := by
  have hφ : Measurable fun q : ℝ × (ℕ → ℝ) => (q.2, t - q.1) :=
    measurable_snd.prodMk (measurable_const.sub measurable_fst)
  have hS : MeasurableSet {q : ℝ × (ℕ → ℝ) | cnt q.2 (t - q.1) = m ∧ res q.2 (t - q.1) ∈ A} :=
    (hφ (measurableSet_cnt_eq m)).inter (hφ (measurable_res hA))
  exact measurable_measure_prodMk_left hS

/-- First step when no jump occurs before `t`. -/
lemma refMeasure_cnt_zero {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    refMeasure k i {h | cnt h t = 0 ∧ res h t ∈ A} =
      ENNReal.ofReal (Real.exp (-(k i * t))) * refMeasure k i A := by
  rw [refMeasure_apply_split k i (measurableSet_cnt_res t 0 hA), refMeasure_apply_split k i hA]
  have hF : Measurable fun y : ℝ => refMeasure k (i + 1) {g | cons y g ∈ A} := by
    have : MeasurableSet {q : ℝ × (ℕ → ℝ) | cons q.1 q.2 ∈ A} := measurable_cons hA
    exact measurable_measure_prodMk_left this
  have hpos : ∀ᵐ x ∂expDist (k i), 0 < x := by
    simpa [expLaw_of_pos (hk i)] using ae_pos_expLaw (hk i)
  rw [expLaw_of_pos (hk i), ← lintegral_expDist_shift ht _ hF]
  apply lintegral_congr_ae
  filter_upwards [hpos] with x hx
  by_cases hxt : t < x
  · rw [Set.indicator_of_mem (show x ∈ Ioi t from hxt)]
    apply measure_congr
    filter_upwards [ae_good hk (i + 1)] with g hg
    have hcg : cons x g ∈ Good := (good_iff_cons x g).2 ⟨hx, hg⟩
    obtain ⟨h1, h2⟩ := cnt_res_of_lt hcg ht (by simpa using hxt)
    simp only [cons_zero, tail_cons] at h2
    rw [h1, h2]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ Ioi t from hxt)]
    apply measure_mono_null _ (refMeasure_good_compl hk (i + 1))
    intro g hg' hg
    have hcg : cons x g ∈ Good := (good_iff_cons x g).2 ⟨hx, hg⟩
    obtain ⟨h1, _⟩ := cnt_res_of_le hcg (by simpa using not_lt.1 hxt)
    have := hg'.1
    omega

/-- First step when a jump occurs before `t`. -/
lemma refMeasure_cnt_succ {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    refMeasure k i {h | cnt h t = m + 1 ∧ res h t ∈ A} =
      ∫⁻ x, (Iic t).indicator (fun x => refMeasure k (i + 1)
        {g | cnt g (t - x) = m ∧ res g (t - x) ∈ A}) x ∂expLaw (k i) := by
  rw [refMeasure_apply_split k i (measurableSet_cnt_res t (m + 1) hA)]
  apply lintegral_congr_ae
  filter_upwards [ae_pos_expLaw (hk i)] with x hx
  by_cases hxt : x ≤ t
  · rw [Set.indicator_of_mem (show x ∈ Iic t from hxt)]
    apply measure_congr
    filter_upwards [ae_good hk (i + 1)] with g hg
    have hcg : cons x g ∈ Good := (good_iff_cons x g).2 ⟨hx, hg⟩
    obtain ⟨h1, h2⟩ := cnt_res_of_le hcg (by simpa using hxt)
    simp only [cons_zero, tail_cons] at h1 h2
    rw [h1, h2]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ Iic t from hxt)]
    apply measure_mono_null _ (refMeasure_good_compl hk (i + 1))
    intro g hg' hg
    have hcg : cons x g ∈ Good := (good_iff_cons x g).2 ⟨hx, hg⟩
    obtain ⟨h1, _⟩ := cnt_res_of_lt hcg ht (by simpa using not_le.1 hxt)
    have := hg'.1
    omega

/-- **Markov property at a fixed time**, split by the number of jumps. -/
lemma refMeasure_cnt_res {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (m : ℕ) (i : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    refMeasure k i {h | cnt h t = m ∧ res h t ∈ A} =
      refMeasure k i {h | cnt h t = m ∧ res h t ∈ univ} * refMeasure k (st i m) A := by
  induction m generalizing i t with
  | zero =>
    rw [refMeasure_cnt_zero hk i ht hA, refMeasure_cnt_zero hk i ht MeasurableSet.univ]
    simp
  | succ m ih =>
    rw [refMeasure_cnt_succ hk i ht m hA, refMeasure_cnt_succ hk i ht m MeasurableSet.univ,
      st_succ, ← lintegral_mul_const _ ((measurable_section_cnt_res t m MeasurableSet.univ
          _).indicator
        measurableSet_Iic)]
    apply lintegral_congr
    intro x
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem (show x ∈ Iic t from hxt), Set.indicator_of_mem (show x ∈ Iic t
        from hxt)]
      exact ih (i + 1) (by linarith)
    · rw [Set.indicator_of_notMem (show x ∉ Iic t from hxt),
        Set.indicator_of_notMem (show x ∉ Iic t from hxt), zero_mul]

lemma measurable_chain (i : Fin 2) (t : ℝ) : Measurable fun h : ℕ → ℝ => chain i h t := by
  have : Measurable fun h : ℕ → ℝ => cnt h t :=
    measurable_cnt.comp (measurable_id.prodMk measurable_const)
  exact (measurable_from_top (f := st i)).comp this

/-- **Markov property at a fixed time** in terms of the current state. -/
lemma refMeasure_chain_res {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i s : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    refMeasure k i {h | chain i h t = s ∧ res h t ∈ A} =
      refMeasure k i {h | chain i h t = s} * refMeasure k s A := by
  classical
  have hdecomp : ∀ B : Set (ℕ → ℝ), {h | chain i h t = s ∧ res h t ∈ B} =
      ⋃ m, (if st i m = s then {h | cnt h t = m ∧ res h t ∈ B} else ∅) := by
    intro B
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, chain]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨cnt h t, by simp only [h1, ite_true]; exact ⟨rfl, h2⟩⟩
    · rintro ⟨m, hm⟩
      split_ifs at hm with hms
      · obtain ⟨rfl, h2⟩ := hm
        exact ⟨hms, h2⟩
      · exact absurd hm (Set.notMem_empty h)
  have hdisj : ∀ B : Set (ℕ → ℝ), Pairwise (Function.onFun Disjoint fun m =>
      (if st i m = s then {h : ℕ → ℝ | cnt h t = m ∧ res h t ∈ B} else ∅)) := by
    intro B m m' hmm'
    simp only [Function.onFun]
    split_ifs
    · rw [Set.disjoint_left]
      rintro h ⟨h1, _⟩ ⟨h2, _⟩
      exact hmm' (h1.symm.trans h2)
    all_goals simp
  have hmeas : ∀ B : Set (ℕ → ℝ), MeasurableSet B → ∀ m,
      MeasurableSet (if st i m = s then {h : ℕ → ℝ | cnt h t = m ∧ res h t ∈ B} else ∅) := by
    intro B hB m
    split_ifs
    · exact measurableSet_cnt_res t m hB
    · exact MeasurableSet.empty
  have huniv : {h : ℕ → ℝ | chain i h t = s} = {h | chain i h t = s ∧ res h t ∈ univ} := by simp
  rw [huniv, hdecomp A, hdecomp univ, measure_iUnion (hdisj A) (hmeas A hA),
    measure_iUnion (hdisj univ) (hmeas univ MeasurableSet.univ), ← ENNReal.tsum_mul_right]
  congr 1
  funext m
  split_ifs with hms
  · rw [refMeasure_cnt_res hk m i ht hA, hms]
  · simp

/-- Transition function of the reference chain. -/
noncomputable def pRef (k : Fin 2 → ℝ) (a b : Fin 2) (u : ℝ) : ℝ≥0∞ :=
  refMeasure k a {h | chain a h u = b}

/-- **Finite-dimensional laws** of the reference chain. -/
lemma refMeasure_fdd {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (n : ℕ) (i : Fin 2) (t : ℕ → ℝ)
    (htm : StrictMono t) (ht0 : 0 ≤ t 0) (s : ℕ → Fin 2) :
    refMeasure k i {h | ∀ j ≤ n, chain i h (t j) = s j} =
      pRef k i (s 0) (t 0) * ∏ j ∈ Finset.range n, pRef k (s j) (s (j + 1)) (t (j + 1) - t j) := by
  induction n generalizing i t s with
  | zero =>
    simp only [Nat.le_zero, forall_eq, Finset.range_zero, Finset.prod_empty, mul_one]
    rfl
  | succ n ih =>
    set t' : ℕ → ℝ := fun j => t (j + 1) - t 0 with ht'
    set s' : ℕ → Fin 2 := fun j => s (j + 1) with hs'
    have htm' : StrictMono t' := fun a b hab => by
      simp only [ht']; linarith [htm (Nat.succ_lt_succ hab)]
    have ht0' : 0 ≤ t' 0 := by simp only [ht']; linarith [htm (Nat.zero_lt_one)]
    set A := {g : ℕ → ℝ | ∀ j ≤ n, chain (s 0) g (t' j) = s' j} with hAdef
    have hA : MeasurableSet A := by
      simp only [hAdef, Set.ofPred_forall]
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
      exact measurable_chain _ _ (measurableSet_singleton _)
    have hset : {h : ℕ → ℝ | ∀ j ≤ n + 1, chain i h (t j) = s j} =ᵐ[refMeasure k i]
        {h | chain i h (t 0) = s 0 ∧ res h (t 0) ∈ A} := by
      filter_upwards [ae_good hk i] with h hg
      constructor
      · intro H
        refine ⟨H 0 (Nat.zero_le _), fun j hj => ?_⟩
        have := H (j + 1) (by omega)
        rw [show t (j + 1) = t 0 + t' j by simp [ht'], chain_add hg ht0 (by
          linarith [htm'.monotone (Nat.zero_le j)]), H 0 (Nat.zero_le _)] at this
        exact this
      · rintro ⟨H0, H⟩ j hj
        cases j with
        | zero => exact H0
        | succ j =>
          have := H j (by omega)
          rw [show t (j + 1) = t 0 + t' j by simp [ht'], chain_add hg ht0 (by
            linarith [htm'.monotone (Nat.zero_le j)]), H0]
          exact this
    rw [measure_congr hset, refMeasure_chain_res hk i (s 0) ht0 hA, hAdef, ih (s 0) t' htm' ht0' s',
      Finset.prod_range_succ']
    simp only [pRef, ht', hs']
    congr 1
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [show t (j + 1 + 1) - t 0 - (t (j + 1) - t 0) = t (j + 1 + 1) - t (j + 1) by ring]

/-! ## One-dimensional marginals of the reference chain -/

lemma expLaw_Ioi {k : ℝ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    expLaw k (Ioi u) = ENNReal.ofReal (Real.exp (-(k * u))) := by
  rw [expLaw_of_pos hk]
  have h1 := lintegral_expDist_shift (k := k) hu (fun _ => 1) measurable_const
  have := isProbabilityMeasure_expDist hk
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [← h1, ← lintegral_indicator_one measurableSet_Ioi]
  rfl

lemma measurable_pRef (k : Fin 2 → ℝ) (a b : Fin 2) : Measurable fun u : ℝ => pRef k a b u := by
  have hS : MeasurableSet {q : ℝ × (ℕ → ℝ) | chain a q.2 q.1 = b} := by
    have : Measurable fun q : ℝ × (ℕ → ℝ) => cnt q.2 q.1 :=
      measurable_cnt.comp (measurable_snd.prodMk measurable_fst)
    exact ((measurable_from_top (f := st a)).comp this) (measurableSet_singleton b)
  exact measurable_measure_prodMk_left hS

/-- **Renewal equation** for the marginals. -/
lemma pRef_renewal {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i b : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    pRef k i b u = (if i = b then ENNReal.ofReal (Real.exp (-(k i * u))) else 0) +
      ∫⁻ x, (Iic u).indicator (fun x => pRef k (i + 1) b (u - x)) x ∂expLaw (k i) := by
  have hmeasS : MeasurableSet {h : ℕ → ℝ | chain i h u = b} :=
    measurable_chain i u (measurableSet_singleton b)
  rw [pRef, refMeasure_apply_split k i hmeasS]
  have hpt : ∀ᵐ x ∂expLaw (k i), refMeasure k (i + 1) {g | cons x g ∈ {h | chain i h u = b}} =
      (Ioi u).indicator (fun _ => if i = b then (1 : ℝ≥0∞) else 0) x +
      (Iic u).indicator (fun x => pRef k (i + 1) b (u - x)) x := by
    filter_upwards [ae_pos_expLaw (hk i)] with x hx
    by_cases hxu : x ≤ u
    · rw [Set.indicator_of_notMem (show x ∉ Ioi u by simpa using hxu),
        Set.indicator_of_mem (show x ∈ Iic u from hxu), zero_add, pRef]
      apply measure_congr
      filter_upwards [ae_good hk (i + 1)] with g hg
      have hcg : cons x g ∈ Good := (good_iff_cons x g).2 ⟨hx, hg⟩
      obtain ⟨h1, _⟩ := cnt_res_of_le hcg (by simpa using hxu)
      simp only [cons_zero, tail_cons] at h1
      change (chain i (cons x g) u = b ↔ chain (i + 1) g (u - x) = b)
      rw [chain, chain, h1, st_succ]
    · rw [Set.indicator_of_mem (show x ∈ Ioi u by simpa using hxu),
        Set.indicator_of_notMem (show x ∉ Iic u from hxu), add_zero]
      have hset : {g : ℕ → ℝ | chain i (cons x g) u = b} =ᵐ[refMeasure k (i + 1)]
          (if i = b then univ else ∅) := by
        filter_upwards [ae_good hk (i + 1)] with g hg
        have hcg : cons x g ∈ Good := (good_iff_cons x g).2 ⟨hx, hg⟩
        obtain ⟨h1, _⟩ := cnt_res_of_lt hcg hu (by simpa using not_le.1 hxu)
        change (chain i (cons x g) u = b ↔ g ∈ (if i = b then univ else ∅))
        rw [chain, h1, st_zero]
        split_ifs <;> simp_all
      rw [measure_congr hset]
      split_ifs <;> simp
  rw [lintegral_congr_ae hpt, lintegral_add_left (Measurable.indicator measurable_const
      measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi, setLIntegral_const, expLaw_Ioi (hk i) hu]
  congr 1
  split_ifs <;> simp

/-- Real-valued transition function. -/
noncomputable def aR (k : Fin 2 → ℝ) (a b : Fin 2) (u : ℝ) : ℝ := (pRef k a b u).toReal

lemma pRef_ne_top (k : Fin 2 → ℝ) (a b : Fin 2) (u : ℝ) : pRef k a b u ≠ ⊤ := measure_ne_top _ _

lemma pRef_eq_ofReal (k : Fin 2 → ℝ) (a b : Fin 2) (u : ℝ) :
    pRef k a b u = ENNReal.ofReal (aR k a b u) := (ENNReal.ofReal_toReal (pRef_ne_top k a b u)).symm

lemma aR_nonneg (k : Fin 2 → ℝ) (a b : Fin 2) (u : ℝ) : 0 ≤ aR k a b u := ENNReal.toReal_nonneg

lemma aR_le_one (k : Fin 2 → ℝ) (a b : Fin 2) (u : ℝ) : aR k a b u ≤ 1 := by
  unfold aR pRef
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma measurable_aR (k : Fin 2 → ℝ) (a b : Fin 2) : Measurable (aR k a b) :=
  (measurable_pRef k a b).ennreal_toReal

lemma intervalIntegrable_exp_mul_aR (k : Fin 2 → ℝ) (a b : Fin 2) (c : ℝ) (x y : ℝ) :
    IntervalIntegrable (fun z => Real.exp (c * z) * aR k a b z) volume x y := by
  have hc : Continuous fun z => Real.exp (c * z) := by fun_prop
  rw [intervalIntegrable_iff]
  have h1 := (intervalIntegrable_iff.1 (hc.intervalIntegrable (μ := volume) x y))
  refine Integrable.mul_bdd (c := 1) h1 (measurable_aR k a b).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (aR_nonneg k a b z)]; exact aR_le_one k a b z

/-- **Renewal equation**, real form after the substitution `y = u - x`. -/
lemma aR_renewal {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i b : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    aR k i b u = Real.exp (-(k i * u)) * ((if i = b then 1 else 0) +
      k i * ∫ y in (0 : ℝ)..u, Real.exp (k i * y) * aR k (i + 1) b y) := by
  have hmeas : Measurable fun x => pRef k (i + 1) b (u - x) :=
    (measurable_pRef k (i + 1) b).comp (measurable_const.sub measurable_id)
  set f : ℝ → ℝ := fun x => k i * Real.exp (-(k i * x)) * aR k (i + 1) b (u - x) with hfdef
  have hfm : Measurable f := by
    simp only [hfdef]
    exact (by fun_prop : Measurable fun x => k i * Real.exp (-(k i * x))).mul
      ((measurable_aR k (i + 1) b).comp (measurable_const.sub measurable_id))
  have hf0 : ∀ x, 0 ≤ x → 0 ≤ f x := fun x _ => by
    simp only [hfdef]; have := aR_nonneg k (i + 1) b (u - x); have := hk i; positivity
  have hfint : IntegrableOn f (Icc 0 u) := by
    refine Integrable.mono' (g := fun _ => k i) (integrableOn_const (by simp))
        hfm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x hx.1)]
    simp only [hfdef]
    have h1 : Real.exp (-(k i * x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := hk i; have := hx.1; nlinarith
    have h2 := aR_le_one k (i + 1) b (u - x)
    have h3 := aR_nonneg k (i + 1) b (u - x)
    have h4 := hk i
    calc k i * Real.exp (-(k i * x)) * aR k (i + 1) b (u - x) ≤ k i * 1 * 1 := by gcongr
      _ = k i := by ring
  have hL : ∫⁻ x, (Iic u).indicator (fun x => pRef k (i + 1) b (u - x)) x ∂expLaw (k i) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..u, f x) := by
    rw [expLaw_of_pos (hk i), lintegral_expDist _ (hmeas.indicator measurableSet_Iic),
      intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hfint ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun x hx => hf0 x hx.1)),
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
    congr 1
    ext x
    by_cases hx0 : 0 ≤ x
    · by_cases hxu : x ≤ u
      · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx0),
          Set.indicator_of_mem (show x ∈ Icc 0 u from ⟨hx0, hxu⟩),
          Set.indicator_of_mem (show x ∈ Iic u from hxu), pRef_eq_ofReal, hfdef,
          ← ENNReal.ofReal_mul (by have := hk i; positivity)]
      · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx0),
          Set.indicator_of_notMem (show x ∉ Icc 0 u from fun h => hxu h.2),
          Set.indicator_of_notMem (show x ∉ Iic u from hxu), mul_zero]
    · rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx0),
        Set.indicator_of_notMem (show x ∉ Icc 0 u from fun h => hx0 h.1)]
  have hI0 : 0 ≤ ∫ x in (0 : ℝ)..u, f x :=
    intervalIntegral.integral_nonneg hu fun x hx => hf0 x hx.1
  have hren := pRef_renewal hk i b hu
  rw [hL] at hren
  have hsub : ∫ x in (0 : ℝ)..u, f x =
      Real.exp (-(k i * u)) * (k i * ∫ y in (0 : ℝ)..u, Real.exp (k i * y) * aR k (i + 1) b y) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun y => k i * Real.exp (-(k i * (u - y))) * aR k (i + 1) b y) (a := 0) (b := u) u
    simp only [sub_sub_cancel, sub_self, sub_zero] at h1
    change ∫ x in (0 : ℝ)..u, k i * Real.exp (-(k i * x)) * aR k (i + 1) b (u - x) = _
    rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    rw [show -(k i * (u - y)) = -(k i * u) + k i * y by ring, Real.exp_add]
    ring
  rw [show aR k i b u = (pRef k i b u).toReal from rfl, hren,
    ENNReal.toReal_add (by split_ifs <;> simp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hI0,
        hsub]
  split_ifs
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]; ring
  · simp

/-- Right-hand side of the renewal equation, defined for all times. -/
noncomputable def Gf (k : Fin 2 → ℝ) (b i : Fin 2) (u : ℝ) : ℝ :=
  Real.exp (-(k i * u)) * ((if i = b then 1 else 0) +
    k i * ∫ y in (0 : ℝ)..u, Real.exp (k i * y) * aR k (i + 1) b y)

lemma continuous_Gf (k : Fin 2 → ℝ) (b i : Fin 2) : Continuous (Gf k b i) := by
  unfold Gf
  have := intervalIntegral.continuous_primitive
    (fun x y => intervalIntegrable_exp_mul_aR k (i + 1) b (k i) x y) 0
  fun_prop

lemma aR_eq_Gf {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (b i : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    aR k i b u = Gf k b i u := aR_renewal hk i b hu

lemma Gf_zero (k : Fin 2 → ℝ) (b i : Fin 2) : Gf k b i 0 = if i = b then 1 else 0 := by
  simp [Gf]

lemma hasDerivAt_Gf {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (b i : Fin 2) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Gf k b i) (-(k i) * Gf k b i u + k i * Gf k b (i + 1) u) u := by
  set φ : ℝ → ℝ := fun y => Real.exp (k i * y) * aR k (i + 1) b y with hφ
  have hφm : Measurable φ := by
    simp only [hφ]; exact (by fun_prop : Measurable fun y => Real.exp (k i * y)).mul (measurable_aR
        _ _ _)
  have hφc : ContinuousAt φ u := by
    have h1 : (fun y => Real.exp (k i * y) * Gf k b (i + 1) y) =ᶠ[nhds u] φ := by
      filter_upwards [lt_mem_nhds hu] with y hy
      simp only [hφ]; rw [aR_eq_Gf hk b (i + 1) hy.le]
    exact ((by fun_prop : Continuous fun y => Real.exp (k i * y)).mul
      (continuous_Gf k b (i + 1))).continuousAt.congr h1
  have hP : HasDerivAt (fun v => ∫ y in (0 : ℝ)..v, φ y) (φ u) u :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_exp_mul_aR k (i + 1) b (k i) 0 u)
      hφm.stronglyMeasurable.stronglyMeasurableAtFilter hφc
  have hE : HasDerivAt (fun v => Real.exp (-(k i * v))) (-(k i) * Real.exp (-(k i * u))) u := by
    have h1 : HasDerivAt (fun v => -(k i * v)) (-(k i)) u := by
      have := (hasDerivAt_id u).const_mul (-(k i))
      convert this using 1
      · ext y; simp
      · simp
    convert h1.exp using 1; ring
  have hG := hE.mul ((hP.const_mul (k i)).const_add (if i = b then (1 : ℝ) else 0))
  refine (show HasDerivAt (Gf k b i) _ u from hG).congr_deriv ?_
  rw [← aR_eq_Gf hk b (i + 1) hu.le]
  simp only [hφ, Gf]
  have : Real.exp (-(k i * u)) * Real.exp (k i * u) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (k i * aR k (i + 1) b u) * this

lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ u, 0 < u → HasDerivAt f 0 u) {u : ℝ} (hu : 0 ≤ u) : f u = f 0 := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]
  · obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hc.continuousOn
      (fun x hx => hd x hx.1)
    have : f u - f 0 = 0 := by
      have hne : u - 0 ≠ 0 := by linarith
      field_simp at hc'
      linarith
    linarith

/-- Stationary law of the two-state chain. -/
noncomputable def sd (k : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then k 1 / (k 0 + k 1) else k 0 / (k 0 + k 1)

/-- Transition probabilities of the two-state chain. -/
noncomputable def tp (k : Fin 2 → ℝ) (i j : Fin 2) (t : ℝ) : ℝ :=
  sd k j + ((if i = j then (1 : ℝ) else 0) - sd k j) * Real.exp (-(k 0 + k 1) * t)

/-- **Marginals of the reference chain.** -/
theorem aR_eq_tp {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i b : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    aR k i b u = tp k i b u := by
  have hs : 0 < k 0 + k 1 := by linarith [hk 0, hk 1]
  -- the conserved combination
  have hW : k 1 * Gf k b 0 u + k 0 * Gf k b 1 u = k 1 * Gf k b 0 0 + k 0 * Gf k b 1 0 := by
    apply eq_of_hasDerivAt_zero (f := fun v => k 1 * Gf k b 0 v + k 0 * Gf k b 1 v) _ _ hu
    · exact ((continuous_Gf k b 0).const_smul (k 1)).add ((continuous_Gf k b 1).const_smul (k 0))
    · intro v hv
      have h0 := hasDerivAt_Gf hk b 0 hv
      have h1 := hasDerivAt_Gf hk b 1 hv
      simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl] at h0 h1
      convert (h0.const_mul (k 1)).add (h1.const_mul (k 0)) using 1
      ring
  have hV : Real.exp ((k 0 + k 1) * u) * (Gf k b 0 u - Gf k b 1 u) =
      Real.exp ((k 0 + k 1) * 0) * (Gf k b 0 0 - Gf k b 1 0) := by
    apply eq_of_hasDerivAt_zero (f := fun v => Real.exp ((k 0 + k 1) * v) * (Gf k b 0 v - Gf k b 1
        v))
      _ _ hu
    · exact (by fun_prop : Continuous fun v => Real.exp ((k 0 + k 1) * v)).mul
        ((continuous_Gf k b 0).sub (continuous_Gf k b 1))
    · intro v hv
      have h0 := hasDerivAt_Gf hk b 0 hv
      have h1 := hasDerivAt_Gf hk b 1 hv
      simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl] at h0 h1
      have hE : HasDerivAt (fun v => Real.exp ((k 0 + k 1) * v))
          ((k 0 + k 1) * Real.exp ((k 0 + k 1) * v)) v := by
        have h := ((hasDerivAt_id' v).const_mul (k 0 + k 1)).exp
        rw [mul_one] at h
        convert h using 1; ring
      convert hE.mul (h0.sub h1) using 1
      simp only [Pi.sub_apply]
      ring
  rw [Gf_zero, Gf_zero] at hW hV
  rw [aR_eq_Gf hk b i hu]
  simp only [mul_zero, Real.exp_zero, one_mul] at hV
  have hexp : Real.exp ((k 0 + k 1) * u) * Real.exp (-(k 0 + k 1) * u) = 1 := by
    rw [← Real.exp_add, show (k 0 + k 1) * u + -(k 0 + k 1) * u = 0 by ring, Real.exp_zero]
  set E := Real.exp (-(k 0 + k 1) * u) with hEdef
  set δ0 : ℝ := if (0 : Fin 2) = b then 1 else 0 with hδ0
  set δ1 : ℝ := if (1 : Fin 2) = b then 1 else 0 with hδ1
  have hD : Gf k b 0 u - Gf k b 1 u = (δ0 - δ1) * E := by
    rw [← hV]; linear_combination (-(Gf k b 0 u - Gf k b 1 u)) * hexp
  have hG0 : Gf k b 0 u = (k 1 * δ0 + k 0 * δ1 + k 0 * (δ0 - δ1) * E) / (k 0 + k 1) := by
    field_simp
    linear_combination hW + k 0 * hD
  have hG1 : Gf k b 1 u = (k 1 * δ0 + k 0 * δ1 - k 1 * (δ0 - δ1) * E) / (k 0 + k 1) := by
    field_simp
    linear_combination hW - k 1 * hD
  unfold tp sd
  rw [← hEdef]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [hG0]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp [hδ0, hδ1]; field_simp; ring
    · simp [hδ0, hδ1]; field_simp
  · rw [hG1]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp [hδ0, hδ1]; field_simp; ring
    · simp [hδ0, hδ1]; field_simp; ring

/-- **Finite-dimensional laws of the reference chain**, in closed form. -/
theorem refMeasure_fdd_real {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (n : ℕ) (i : Fin 2) (t : ℕ → ℝ)
    (htm : StrictMono t) (ht0 : 0 ≤ t 0) (s : ℕ → Fin 2) :
    (refMeasure k i).real {h | ∀ j ≤ n, chain i h (t j) = s j} =
      tp k i (s 0) (t 0) * ∏ j ∈ Finset.range n, tp k (s j) (s (j + 1)) (t (j + 1) - t j) := by
  rw [measureReal_def, refMeasure_fdd hk n i t htm ht0 s, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  · exact aR_eq_tp hk i (s 0) ht0
  · apply Finset.prod_congr rfl
    intro j _
    exact aR_eq_tp hk _ _ (by linarith [htm (Nat.lt_succ_self j)])

end A1

section A2

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
/-! ## Dyadic times -/

/-- Nonnegative dyadic rationals. -/
def Dy : Set ℝ := {t | ∃ m j : ℕ, t = (j : ℝ) / 2 ^ m}

lemma Dy_countable : Dy.Countable := by
  have : Dy = (fun p : ℕ × ℕ => (p.2 : ℝ) / 2 ^ p.1) '' univ := by
    ext t; simp [Dy, eq_comm]
  rw [this]
  exact (Set.countable_univ).image _

instance : Countable Dy := Dy_countable.to_subtype

lemma Dy_nonneg {t : ℝ} (ht : t ∈ Dy) : 0 ≤ t := by
  obtain ⟨m, j, rfl⟩ := ht; positivity

lemma grid_mem (M j : ℕ) : (j : ℝ) / 2 ^ M ∈ Dy := ⟨M, j, rfl⟩

/-- Dyadics are dense in `[0, ∞)`. -/
lemma exists_Dy_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ t ∈ Dy, a < t ∧ t < b := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (b - a) < 2 ^ m := pow_unbounded_of_one_lt _ (by norm_num)
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hm' : 1 < (b - a) * 2 ^ m := by
    rw [div_lt_iff₀ (by linarith)] at hm; linarith
  refine ⟨((⌊a * 2 ^ m⌋₊ + 1 : ℕ) : ℝ) / 2 ^ m, grid_mem _ _, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ hpos]
    push_cast
    have := Nat.floor_le (show 0 ≤ a * 2 ^ m by positivity)
    nlinarith

/-- Size of the level-`M` grid `{j / 2 ^ M : j ≤ M 2 ^ M}`. -/
def gN (M : ℕ) : ℕ := M * 2 ^ M + 1

/-- Level-`M` grid point. -/
noncomputable def gpt (M : ℕ) (j : Fin (gN M)) : Dy := ⟨(j : ℝ) / 2 ^ M, grid_mem _ _⟩

/-- Every finite set of dyadics lies in some grid. -/
lemma finset_subset_grid (J : Finset Dy) : ∃ M, ∀ t ∈ J, ∃ j : Fin (gN M), gpt M j = t := by
  classical
  -- a bound on levels and values
  have hrep : ∀ t : Dy, ∃ m j : ℕ, (t : ℝ) = (j : ℝ) / 2 ^ m := fun t => t.2
  choose mf jf hf using hrep
  obtain ⟨V, hV⟩ : ∃ V : ℕ, ∀ t ∈ J, (t : ℝ) ≤ V := by
    obtain ⟨V, hV⟩ := exists_nat_ge (∑ t ∈ J, (t : ℝ))
    refine ⟨V, fun t ht => le_trans ?_ hV⟩
    exact Finset.single_le_sum (f := fun t : Dy => (t : ℝ)) (fun s _ => Dy_nonneg s.2) ht
  set M := max V (∑ t ∈ J, mf t) with hM
  refine ⟨M, fun t ht => ?_⟩
  have hmle : mf t ≤ M := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht)
    (le_max_right _ _)
  set j := jf t * 2 ^ (M - mf t) with hj
  have hval : (t : ℝ) = (j : ℝ) / 2 ^ M := by
    rw [hf t, hj]
    push_cast
    rw [show (2 : ℝ) ^ M = 2 ^ (M - mf t) * 2 ^ mf t by rw [← pow_add]; congr 1; omega]
    field_simp
  have hjlt : j < gN M := by
    have h1 : (j : ℝ) ≤ V * 2 ^ M := by
      have := hV t ht
      rw [hval, div_le_iff₀ (by positivity)] at this
      exact this
    have h2 : (V : ℝ) * 2 ^ M ≤ M * 2 ^ M := by
      gcongr; exact_mod_cast le_max_left _ _
    have h3 : (j : ℝ) ≤ M * 2 ^ M := h1.trans h2
    have : j ≤ M * 2 ^ M := by exact_mod_cast h3
    unfold gN; omega
  exact ⟨⟨j, hjlt⟩, Subtype.ext hval.symm⟩

/-- Grid restriction. -/
noncomputable def gridRes (M : ℕ) (y : Dy → Fin 2) : Fin (gN M) → Fin 2 := fun j => y (gpt M j)

lemma measurable_gridRes (M : ℕ) : Measurable (gridRes M) := by
  rw [measurable_pi_iff]; intro j; exact measurable_pi_apply _

/-- **Uniqueness of laws on dyadic paths** from grid probabilities. -/
lemma measure_eq_of_grid {ν₁ ν₂ : Measure (Dy → Fin 2)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂]
    (h : ∀ M (f : Fin (gN M) → Fin 2), ν₁ {y | gridRes M y = f} = ν₂ {y | gridRes M y = f}) :
    ν₁ = ν₂ := by
  have hmap : ∀ M, ν₁.map (gridRes M) = ν₂.map (gridRes M) := by
    intro M
    apply Measure.ext_of_singleton
    intro f
    rw [Measure.map_apply (measurable_gridRes M) (measurableSet_singleton f),
      Measure.map_apply (measurable_gridRes M) (measurableSet_singleton f)]
    exact h M f
  refine ext_of_generate_finite (measurableCylinders fun _ : Dy => Fin 2)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders s).1 hs
  obtain ⟨M, hM⟩ := finset_subset_grid J
  choose idx hidx using hM
  have hcyl : cylinder J S = gridRes M ⁻¹' {f | (fun t : J => f (idx t t.2)) ∈ S} := by
    ext y
    simp only [cylinder, Set.mem_preimage, Set.mem_ofPred_eq, gridRes]
    rw [show (fun t : J => y (gpt M (idx t t.2))) = fun t : J => y t by
      funext t; rw [hidx t t.2]]
    rfl
  have hB : MeasurableSet {f : Fin (gN M) → Fin 2 | (fun t : J => f (idx t t.2)) ∈ S} :=
    MeasurableSet.of_discrete
  rw [hcyl, ← Measure.map_apply (measurable_gridRes M) hB, ← Measure.map_apply (measurable_gridRes
      M) hB,
    hmap M]

/-- Sampling a path at the dyadic times. -/
def samp (P : ℝ → Fin 2) : Dy → Fin 2 := fun q => P q

/-- The closed-form finite-dimensional law on a grid. -/
noncomputable def fddVal (k : Fin 2 → ℝ) (i : Fin 2) (t : ℕ → ℝ) (s : ℕ → Fin 2) (n : ℕ) : ℝ :=
  tp k i (s 0) (t 0) * ∏ j ∈ Finset.range n, tp k (s j) (s (j + 1)) (t (j + 1) - t j)

/-- Grid times and states. -/
noncomputable def gt (M : ℕ) (j : ℕ) : ℝ := (j : ℝ) / 2 ^ M

noncomputable def gs (M : ℕ) (f : Fin (gN M) → Fin 2) (j : ℕ) : Fin 2 :=
  if h : j < gN M then f ⟨j, h⟩ else 0

lemma gt_strictMono (M : ℕ) : StrictMono (gt M) := by
  intro a b hab
  unfold gt
  have : (a : ℝ) < b := by exact_mod_cast hab
  exact div_lt_div_of_pos_right this (by positivity)

lemma grid_set_eq {Ω : Type*} (P : Ω → ℝ → Fin 2) (M : ℕ) (f : Fin (gN M) → Fin 2) :
    {ω | gridRes M (samp (P ω)) = f} = {ω | ∀ j ≤ gN M - 1, P ω (gt M j) = gs M f j} := by
  ext ω
  simp only [Set.mem_ofPred_eq, gt, gs]
  constructor
  · intro H j hj
    have hj' : j < gN M := by unfold gN at *; omega
    rw [dite_eq_left hj']
    exact congrFun H ⟨j, hj'⟩
  · intro H
    funext j
    have := H j (by have := j.2; omega)
    rw [dite_eq_left j.2] at this
    exact this

lemma grid_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → ℝ → Fin 2) (k : Fin 2 → ℝ) (i : Fin 2)
    (hfdd : ∀ t : ℕ → ℝ, StrictMono t → 0 ≤ t 0 → ∀ (s : ℕ → Fin 2) (n : ℕ),
      μ.real {ω | ∀ j ≤ n, P ω (t j) = s j} = fddVal k i t s n)
    (M : ℕ) (f : Fin (gN M) → Fin 2) :
    μ {ω | gridRes M (samp (P ω)) = f} = ENNReal.ofReal (fddVal k i (gt M) (gs M f) (gN M - 1)) :=
        by
  rw [grid_set_eq, ← hfdd (gt M) (gt_strictMono M) (by simp [gt]) (gs M f) (gN M - 1),
    ofReal_measureReal]

lemma measurable_samp_of {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℝ → Fin 2}
    (hP : Measurable (Function.uncurry P)) : Measurable fun ω => samp (P ω) := by
  rw [measurable_pi_iff]
  intro q
  exact hP.comp (measurable_id.prodMk measurable_const)

lemma measurable_samp_chain (i : Fin 2) : Measurable fun h : ℕ → ℝ => samp (chain i h) := by
  rw [measurable_pi_iff]
  intro q
  exact measurable_chain i q

/-- **The dyadic samples of the given process have the law of those of the reference chain.** -/
theorem map_samp_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Ω → ℝ → Fin 2) (hI : Measurable (Function.uncurry I)) {k : Fin 2 → ℝ}
    (hk : ∀ j, 0 < k j) (i : Fin 2)
    (hfdd : ∀ t : ℕ → ℝ, StrictMono t → 0 ≤ t 0 → ∀ (s : ℕ → Fin 2) (n : ℕ),
      μ.real {ω | ∀ j ≤ n, I ω (t j) = s j} = fddVal k i t s n) :
    μ.map (fun ω => samp (I ω)) = (refMeasure k i).map (fun h => samp (chain i h)) := by
  apply measure_eq_of_grid
  intro M f
  have hmeas : MeasurableSet {y : Dy → Fin 2 | gridRes M y = f} :=
    measurable_gridRes M (measurableSet_singleton f)
  rw [Measure.map_apply (measurable_samp_of hI) hmeas,
    Measure.map_apply (measurable_samp_chain i) hmeas]
  change μ {ω | gridRes M (samp (I ω)) = f} = refMeasure k i {h | gridRes M (samp (chain i h)) = f}
  rw [grid_prob μ I k i hfdd, grid_prob (refMeasure k i) (chain i) k i
    (fun t ht ht0 s n => refMeasure_fdd_real hk n i t ht ht0 s)]

/-! ## Reading holding times off dyadic samples -/

/-- Jump times read off dyadic samples. -/
noncomputable def tau (i : Fin 2) : ℕ → (Dy → Fin 2) → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => fun y => ⨅ t : Dy,
      if tau i n y < ENNReal.ofReal t ∧ y t ≠ st i n then ENNReal.ofReal t else ⊤

lemma measurable_tau (i : Fin 2) : ∀ n, Measurable (tau i n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_tau i n
    refine Measurable.iInf fun t => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt ih measurable_const).inter
      ((measurable_pi_apply t) (measurableSet_singleton (st i n))).compl

/-- Holding times read off dyadic samples. -/
noncomputable def Phi (i : Fin 2) (y : Dy → Fin 2) : ℕ → ℝ :=
  fun n => (tau i (n + 1) y).toReal - (tau i n y).toReal

lemma measurable_Phi (i : Fin 2) : Measurable (Phi i) := by
  rw [measurable_pi_iff]
  intro n
  exact ((measurable_tau i (n + 1)).ennreal_toReal).sub (measurable_tau i n).ennreal_toReal

lemma st_eq_st_iff (i : Fin 2) (a b : ℕ) : st i a = st i b ↔ a % 2 = b % 2 := by
  unfold st
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_add] at this
    omega
  · intro h
    ext
    simp only [Fin.val_add]
    omega

lemma st_succ_ne (i : Fin 2) (n : ℕ) : st i (n + 1) ≠ st i n := by
  rw [Ne, st_eq_st_iff]; omega

lemma tau_samp_chain (i : Fin 2) {h : ℕ → ℝ} (hg : h ∈ Good) :
    ∀ n, tau i n (samp (chain i h)) = ENNReal.ofReal (jt h n)
  | 0 => by simp [tau]
  | n + 1 => by
    have ih := tau_samp_chain i hg n
    have hmono := (jt_strictMono hg)
    simp only [tau]
    rw [ih]
    apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      obtain ⟨t, htD, ht1, ht2⟩ := exists_Dy_between (jt_nonneg hg (n + 1))
        (show jt h (n + 1) < min (jt h (n + 1) + ε) (jt h (n + 2)) from
          lt_min (by linarith [show (0 : ℝ) < ε from hε]) (hmono (by omega)))
      have hc : cnt h t = n + 1 :=
        (cnt_eq_iff hg (Dy_nonneg htD) (n + 1)).2 ⟨ht1.le, lt_of_lt_of_le ht2 (min_le_right _ _)⟩
      refine (iInf_le _ ⟨t, htD⟩).trans ?_
      have hcond : ENNReal.ofReal (jt h n) < ENNReal.ofReal t ∧ samp (chain i h) ⟨t, htD⟩ ≠ st i
          n := by
        refine ⟨(ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (jt_nonneg hg _) ht1)).2
          ((hmono (Nat.lt_succ_self n)).trans ht1), ?_⟩
        simp only [samp, chain, hc]
        exact st_succ_ne i n
      rw [ite_eq_left hcond, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (jt_nonneg hg _) (NNReal.coe_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_lt_of_le ht2 (min_le_left _ _)))
    · refine le_iInf fun t => ?_
      split_ifs with hcond
      · obtain ⟨h1, h2⟩ := hcond
        have ht0 : 0 ≤ (t : ℝ) := Dy_nonneg t.2
        have hlt : jt h n < t := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (jt_nonneg hg n)).1 h1
        simp only [samp, chain] at h2
        have hcge : n + 1 ≤ cnt h t := by
          by_contra hcon
          replace hcon := not_le.1 hcon
          rcases Nat.lt_succ_iff_lt_or_eq.1 hcon with hlt' | heq
          · have := lt_jt_cnt hg ht0
            have := (jt_strictMono hg).monotone (Nat.succ_le_of_lt hlt')
            linarith
          · exact h2 (by rw [heq])
        exact ENNReal.ofReal_le_ofReal ((jt_strictMono hg).monotone hcge |>.trans (jt_cnt_le hg
            ht0))
      · exact le_top

lemma Phi_samp_chain (i : Fin 2) {h : ℕ → ℝ} (hg : h ∈ Good) : Phi i (samp (chain i h)) = h := by
  funext n
  simp only [Phi, tau_samp_chain i hg]
  rw [ENNReal.toReal_ofReal (jt_nonneg hg _), ENNReal.toReal_ofReal (jt_nonneg hg _), jt_succ]
  ring

/-- Regular dyadic samples: the extracted holding times are good and reproduce the samples. -/
def Reg (i : Fin 2) : Set (Dy → Fin 2) :=
  {y | Phi i y ∈ Good ∧ ∀ q : Dy, y q = chain i (Phi i y) q}

lemma measurableSet_Reg (i : Fin 2) : MeasurableSet (Reg i) := by
  change MeasurableSet ({y | Phi i y ∈ Good} ∩ {y | ∀ q : Dy, y q = chain i (Phi i y) q})
  refine (measurable_Phi i measurableSet_Good).inter ?_
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  exact measurableSet_eq_fun (measurable_pi_apply q)
    ((measurable_chain i q).comp (measurable_Phi i))

lemma ae_Reg_ref {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) :
    ∀ᵐ h ∂refMeasure k i, samp (chain i h) ∈ Reg i := by
  filter_upwards [ae_good hk i] with h hg
  refine ⟨by rw [Phi_samp_chain i hg]; exact hg, fun q => ?_⟩
  rw [Phi_samp_chain i hg]; rfl

/-- **Law of the holding times of the given process.** -/
theorem holding_times_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Ω → ℝ → Fin 2) (hI : Measurable (Function.uncurry I)) {k : Fin 2 → ℝ}
    (hk : ∀ j, 0 < k j) (i : Fin 2)
    (hfdd : ∀ t : ℕ → ℝ, StrictMono t → 0 ≤ t 0 → ∀ (s : ℕ → Fin 2) (n : ℕ),
      μ.real {ω | ∀ j ≤ n, I ω (t j) = s j} = fddVal k i t s n) :
    Measurable (fun ω => Phi i (samp (I ω))) ∧
      μ.map (fun ω => Phi i (samp (I ω))) = refMeasure k i ∧
      ∀ᵐ ω ∂μ, samp (I ω) ∈ Reg i := by
  have hS := measurable_samp_of hI
  have hmap := map_samp_eq μ I hI hk i hfdd
  refine ⟨(measurable_Phi i).comp hS, ?_, ?_⟩
  · rw [show (fun ω => Phi i (samp (I ω))) = Phi i ∘ (fun ω => samp (I ω)) from rfl,
      ← Measure.map_map (measurable_Phi i) hS, hmap,
      Measure.map_map (measurable_Phi i) (measurable_samp_chain i)]
    conv_rhs => rw [← Measure.map_id (μ := refMeasure k i)]
    apply Measure.map_congr
    filter_upwards [ae_good hk i] with h hg
    exact Phi_samp_chain i hg
  · have h1 : (μ.map fun ω => samp (I ω)) (Reg i)ᶜ = 0 := by
      rw [hmap, Measure.map_apply (measurable_samp_chain i) (measurableSet_Reg i).compl]
      exact ae_Reg_ref hk i
    rw [Measure.map_apply hS (measurableSet_Reg i).compl] at h1
    exact measure_eq_zero_iff_ae_notMem.1 h1 |>.mono fun ω hω => by simpa using hω

/-- **Linking the path to the chain** off finitely many times on each compact interval. -/
lemma path_eq_chain {P : ℝ → Fin 2} {i : Fin 2} {h : ℕ → ℝ} (hg : h ∈ Good)
    (hsamp : ∀ q : Dy, P q = chain i h q)
    (hj : ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J → ContinuousAt P t) :
    ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J → P t = chain i h t := by
  classical
  intro T hT
  obtain ⟨J, hJ⟩ := hj T hT
  obtain ⟨N, hN⟩ := hg.2 T
  refine ⟨J ∪ (Finset.range (N + 1)).image (jt h), fun t ht htJ => ?_⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
      at htJ
  obtain ⟨htJ1, htJ2⟩ := htJ
  have hcont := hJ t ht htJ1
  set c := cnt h t with hc
  have h1 := jt_cnt_le hg ht.1
  have h2 := lt_jt_cnt hg ht.1
  rw [← hc] at h1 h2
  have hcN : c < N := by
    by_contra hcon
    have := (jt_strictMono hg).monotone (not_lt.1 hcon)
    linarith [ht.2]
  have h1' : jt h c < t := lt_of_le_of_ne h1 (fun heq => htJ2 c (by omega) heq)
  -- `P` is locally constant at `t`
  have hloc : ∀ᶠ s in nhds t, P s = P t := by
    have := hcont.preimage_mem_nhds (isOpen_discrete {P t} |>.mem_nhds rfl)
    exact this
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hloc
  obtain ⟨q, hqD, hq1, hq2⟩ := exists_Dy_between (le_max_of_le_left (jt_nonneg hg c))
    (show max (jt h c) (t - δ) < t from max_lt h1' (by linarith))
  have hqc : cnt h q = c := (cnt_eq_iff hg (Dy_nonneg hqD) c).2
    ⟨(le_max_left _ _).trans hq1.le, hq2.trans h2⟩
  have hPq : P q = P t := hδP (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (jt h c) (t - δ)])
  rw [← hPq, hsamp ⟨q, hqD⟩]
  simp only [chain, hqc, hc]

/-- **Layer (a)**: the switching component is, almost surely and off finitely many times on each
compact interval, the two-state chain driven by holding times whose law is `refMeasure k i`. -/
theorem holding_times {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Ω → ℝ → Fin 2) (hI : Measurable (Function.uncurry I)) {k : Fin 2 → ℝ}
    (hk : ∀ j, 0 < k j) (i : Fin 2)
    (hfdd : ∀ t : ℕ → ℝ, StrictMono t → 0 ≤ t 0 → ∀ (s : ℕ → Fin 2) (n : ℕ),
      μ.real {ω | ∀ j ≤ n, I ω (t j) = s j} = fddVal k i t s n)
    (hjumps : ∀ᵐ ω ∂μ, ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J →
      ContinuousAt (I ω) t) :
    ∃ H : Ω → ℕ → ℝ, Measurable H ∧ μ.map H = refMeasure k i ∧
      ∀ᵐ ω ∂μ, H ω ∈ Good ∧ ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J →
        I ω t = chain i (H ω) t := by
  obtain ⟨hm, hlaw, hreg⟩ := holding_times_law μ I hI hk i hfdd
  refine ⟨_, hm, hlaw, ?_⟩
  filter_upwards [hreg, hjumps] with ω hω hjω
  exact ⟨hω.1, path_eq_chain hω.1 hω.2 hjω⟩

end A2

section B1

open MeasureTheory Filter Set Metric
open scoped NNReal Topology
/-! # Global forward flow of a `C¹` field with a coercive first integral -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {G : E → ℝ}

/-- Uniqueness of forward solutions of `γ' = f γ` for a `C¹` field. -/
lemma ode_unique (hf : ContDiff ℝ 1 f) {a b : ℝ} {γ₁ γ₂ : ℝ → E}
    (h1c : ContinuousOn γ₁ (Icc a b)) (h1d : ∀ t ∈ Ico a b, HasDerivWithinAt γ₁ (f (γ₁ t)) (Ici t)
        t)
    (h2c : ContinuousOn γ₂ (Icc a b)) (h2d : ∀ t ∈ Ico a b, HasDerivWithinAt γ₂ (f (γ₂ t)) (Ici t)
        t)
    (h0 : γ₁ a = γ₂ a) : EqOn γ₁ γ₂ (Icc a b) := by
  obtain ⟨R1, hR1⟩ := (isCompact_Icc.image_of_continuousOn h1c).isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ := (isCompact_Icc.image_of_continuousOn h2c).isBounded.subset_closedBall 0
  set R := max R1 R2
  obtain ⟨K, hK⟩ := (hf.contDiffOn (s := closedBall (0 : E) R)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => closedBall 0 R)
    (K := K) (fun _ _ => hK) h1c h1d ?_ h2c h2d ?_ h0
  · intro t ht
    exact closedBall_subset_closedBall (le_max_left _ _) (hR1 ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  · intro t ht
    exact closedBall_subset_closedBall (le_max_right _ _) (hR2 ⟨t, Ico_subset_Icc_self ht, rfl⟩)

/-- Field cut off above the level `L + 1` of `G`. -/
noncomputable def cutField (f : E → E) (G : E → ℝ) (L : ℝ) (w : E) : E :=
  Real.smoothTransition (L + 1 - G w) • f w

omit [FiniteDimensional ℝ E] in
lemma contDiff_cutField (hf : ContDiff ℝ 1 f) (hG : ContDiff ℝ 1 G) (L : ℝ) :
    ContDiff ℝ 1 (cutField f G L) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub hG)).smul hf

omit [FiniteDimensional ℝ E] in
lemma cutField_eq {L : ℝ} {w : E} (hw : G w ≤ L) : cutField f G L w = f w := by
  simp [cutField, Real.smoothTransition.one_of_one_le (show 1 ≤ L + 1 - G w by linarith)]

lemma hasCompactSupport_cutField (hG : Continuous G)
    (hcoer : ∀ c, Bornology.IsBounded {w | G w ≤ c}) (L : ℝ) :
    HasCompactSupport (cutField f G L) := by
  apply HasCompactSupport.intro (K := {w | G w ≤ L + 1})
    (Metric.isCompact_of_isClosed_isBounded (isClosed_le hG continuous_const) (hcoer _))
  intro w hw
  simp only [Set.mem_ofPred_eq, not_le] at hw
  simp [cutField, Real.smoothTransition.zero_of_nonpos (show L + 1 - G w ≤ 0 by linarith)]

omit [FiniteDimensional ℝ E] in
lemma fderiv_cutField_zero (hcons : ∀ w, fderiv ℝ G w (f w) = 0) (L : ℝ) (w : E) :
    fderiv ℝ G w (cutField f G L w) = 0 := by
  simp [cutField, map_smul, hcons w]

/-- Local flows on `[0, n]` for initial points in `closedBall 0 m`. -/
lemma exists_local_flow (hf : ContDiff ℝ 1 f) (hG : ContDiff ℝ 1 G)
    (hcons : ∀ w, fderiv ℝ G w (f w) = 0) (hcoer : ∀ c, Bornology.IsBounded {w | G w ≤ c})
    (n m : ℕ) : ∃ α : E × ℝ → E, (∀ x ∈ closedBall (0 : E) m, α (x, 0) = x ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt (fun s => α (x, s)) (f (α (x, t))) (Icc 0 n) t) ∧
      ContinuousOn α (closedBall (0 : E) m ×ˢ Icc (0 : ℝ) n) := by
  -- the level bound on the ball
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) m).exists_bound_of_continuousOn
      hG.continuous.continuousOn
  set g := cutField f G L with hgdef
  have hgc : ContDiff ℝ 1 g := contDiff_cutField hf hG L
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_cutField hG.continuous hcoer L) hgc one_ne_zero
  obtain ⟨B, hB⟩ := (hasCompactSupport_cutField (f := f) hG.continuous hcoer
      L).exists_bound_of_continuous
    hgc.continuous
  set B' : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set t₀ : Icc (0 : ℝ) n := ⟨0, le_rfl, hn⟩
  set r : ℝ≥0 := (m : ℝ≥0)
  set a : ℝ≥0 := r + B' * (n : ℝ≥0)
  have hPL : IsPicardLindelof (fun _ => g) t₀ (0 : E) a r B' K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => ?_, ?_⟩
    · exact (hB x).trans (le_max_left _ _)
    · change (B' : ℝ) * max ((n:ℝ) - 0) (0 - 0) ≤ ((r + B' * (n : ℝ≥0) : ℝ≥0) : ℝ) - r
      rw [NNReal.coe_add, NNReal.coe_mul, sub_zero, sub_self, max_eq_left hn]
      simp
  obtain ⟨α, hα', hαc⟩ := hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr : ((r : ℝ≥0) : ℝ) = m := by simp [r]
  have hα : ∀ x ∈ closedBall (0 : E) m, α (x, 0) = x ∧ ∀ t ∈ Icc (0 : ℝ) n,
      HasDerivWithinAt (fun s => α (x, s)) (g (α (x, t))) (Icc 0 n) t := fun x hx =>
    hα' x (by rw [hr]; exact hx)
  rw [hr] at hαc
  refine ⟨α, fun x hx => ⟨(hα x hx).1, fun t ht => ?_⟩, hαc⟩
  have hGx : G x ≤ L := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL x hx)
  -- conservation of `G`
  have hcons' : ∀ s ∈ Icc (0 : ℝ) n, G (α (x, s)) = G x := by
    have hcont : ContinuousOn (fun s => G (α (x, s))) (Icc 0 n) :=
      hG.continuous.comp_continuousOn (fun s hs => ((hα x hx).2 s hs).continuousWithinAt)
    have h0 := constant_of_has_deriv_right_zero hcont (fun s hs => by
      have h1 := (hα x hx).2 s (Ico_subset_Icc_self hs)
      have h2 := ((hG.differentiable one_ne_zero) (α (x, s))).hasFDerivAt.comp_hasDerivWithinAt s h1
      rw [fderiv_cutField_zero hcons L] at h2
      exact h2.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hs.2)
        (Icc_subset_Icc_left hs.1)))
    intro s hs
    rw [h0 s hs, (hα x hx).1]
  have hd := (hα x hx).2 t ht
  rw [hgdef, cutField_eq (hcons' t ht ▸ hGx)] at hd
  exact hd

/-- A `C¹` field with a `C¹` coercive first integral. -/
structure GoodField (f : E → E) (G : E → ℝ) : Prop where
  hf : ContDiff ℝ 1 f
  hG : ContDiff ℝ 1 G
  hcons : ∀ w, fderiv ℝ G w (f w) = 0
  hcoer : ∀ c, Bornology.IsBounded {w | G w ≤ c}

/-- The local flows. -/
noncomputable def lflow (hF : GoodField f G) (n m : ℕ) : E × ℝ → E :=
  Classical.choose (exists_local_flow hF.hf hF.hG hF.hcons hF.hcoer n m)

lemma lflow_spec (hF : GoodField f G) (n m : ℕ) :
    (∀ x ∈ closedBall (0 : E) m, lflow hF n m (x, 0) = x ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt (fun s => lflow hF n m (x, s))
        (f (lflow hF n m (x, t))) (Icc 0 n) t) ∧
      ContinuousOn (lflow hF n m) (closedBall (0 : E) m ×ˢ Icc (0 : ℝ) n) :=
  Classical.choose_spec (exists_local_flow hF.hf hF.hG hF.hcons hF.hcoer n m)

/-- The global forward flow (constant for negative times). -/
noncomputable def gflow (hF : GoodField f G) (t : ℝ) (x : E) : E :=
  lflow hF (⌈max t 0⌉₊ + 1) ⌈‖x‖⌉₊ (x, max t 0)

lemma lflow_deriv_Ici (hF : GoodField f G) {n m : ℕ} {x : E} (hx : x ∈ closedBall (0 : E) m)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) n) :
    HasDerivWithinAt (fun s => lflow hF n m (x, s)) (f (lflow hF n m (x, s))) (Ici s) s :=
  ((lflow_spec hF n m).1 x hx).2 s (Ico_subset_Icc_self hs) |>.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))

lemma lflow_contOn (hF : GoodField f G) {n m : ℕ} {x : E} (hx : x ∈ closedBall (0 : E) m) :
    ContinuousOn (fun s => lflow hF n m (x, s)) (Icc 0 n) := fun s hs =>
  (((lflow_spec hF n m).1 x hx).2 s hs).continuousWithinAt

lemma lflow_agree (hF : GoodField f G) {n n' m m' : ℕ} {x : E} (hx : x ∈ closedBall (0 : E) m)
    (hx' : x ∈ closedBall (0 : E) m') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) (ht' : t ≤ n') :
    lflow hF n m (x, t) = lflow hF n' m' (x, t) := by
  have hmin : t ∈ Icc (0 : ℝ) (min n n') := ⟨ht.1, le_min ht.2 ht'⟩
  refine ode_unique (a := 0) (b := min n n') hF.hf
    ((lflow_contOn hF hx).mono (Icc_subset_Icc_right (min_le_left _ _)))
    (fun s hs => lflow_deriv_Ici hF hx ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
    ((lflow_contOn hF hx').mono (Icc_subset_Icc_right (min_le_right _ _)))
    (fun s hs => lflow_deriv_Ici hF hx' ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
    (by rw [((lflow_spec hF n m).1 x hx).1, ((lflow_spec hF n' m').1 x hx').1]) hmin

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mem_closedBall_ceil (x : E) : x ∈ closedBall (0 : E) ⌈‖x‖⌉₊ := by
  rw [mem_closedBall, dist_zero_right]; exact Nat.le_ceil _

lemma gflow_eq_lflow (hF : GoodField f G) {n m : ℕ} {x : E} (hx : x ∈ closedBall (0 : E) m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) : gflow hF t x = lflow hF n m (x, t) := by
  unfold gflow
  rw [max_eq_left ht.1]
  symm
  apply lflow_agree hF hx (mem_closedBall_ceil x) ht
  have := Nat.le_ceil t
  push_cast; linarith

lemma gflow_of_nonpos (hF : GoodField f G) {t : ℝ} (ht : t ≤ 0) (x : E) : gflow hF t x = x := by
  unfold gflow
  rw [max_eq_right ht]
  exact ((lflow_spec hF _ _).1 x (mem_closedBall_ceil x)).1

@[simp] lemma gflow_zero (hF : GoodField f G) (x : E) : gflow hF 0 x = x :=
  gflow_of_nonpos hF le_rfl x

lemma gflow_max (hF : GoodField f G) (t : ℝ) (x : E) : gflow hF (max t 0) x = gflow hF t x := by
  unfold gflow; rw [max_eq_left (le_max_right t 0)]

lemma hasDerivWithinAt_gflow (hF : GoodField f G) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => gflow hF s x) (f (gflow hF t x)) (Ici t) t := by
  set n := ⌈t⌉₊ + 1
  have htn : t < n := by have := Nat.le_ceil t; simp only [n]; push_cast; linarith
  have hx := mem_closedBall_ceil x
  have h1 := lflow_deriv_Ici hF (n := n) hx ⟨ht, htn⟩
  rw [← gflow_eq_lflow hF hx ⟨ht, htn.le⟩] at h1
  refine h1.congr_of_eventuallyEq ?_ (gflow_eq_lflow hF hx ⟨ht, htn.le⟩)
  filter_upwards [mem_of_superset (Icc_mem_nhdsGE htn) (Icc_subset_Icc_left ht)] with s hs
  exact gflow_eq_lflow hF hx hs

lemma hasDerivAt_gflow (hF : GoodField f G) (x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => gflow hF s x) (f (gflow hF t x)) t := by
  set n := ⌈t⌉₊ + 1
  have htn : t < n := by have := Nat.le_ceil t; simp only [n]; push_cast; linarith
  have hx := mem_closedBall_ceil x
  have h1 := ((lflow_spec hF n _).1 x hx).2 t ⟨ht.le, htn.le⟩
  rw [← gflow_eq_lflow hF hx ⟨ht.le, htn.le⟩] at h1
  have h2 := h1.hasDerivAt (Icc_mem_nhds ht htn)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht htn] with s hs
  exact gflow_eq_lflow hF hx hs

lemma continuousOn_gflow (hF : GoodField f G) :
    ContinuousOn (fun p : ℝ × E => gflow hF p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  simp only [Set.mem_Ici] at ht₀
  set n := ⌈t₀⌉₊ + 1
  set m := ⌈‖x₀‖⌉₊ + 1
  have htn : t₀ < n := by have := Nat.le_ceil t₀; simp only [n]; push_cast; linarith
  have hxm : ‖x₀‖ < m := by have := Nat.le_ceil ‖x₀‖; simp only [m]; push_cast; linarith
  have hc := (lflow_spec hF n m).2
  set V : Set (ℝ × E) := {p | p.1 < n ∧ ‖p.2‖ < m} with hVdef
  have hV : V ∈ 𝓝 (t₀, x₀) := by
    refine IsOpen.mem_nhds ?_ (show (t₀, x₀) ∈ V from ⟨htn, hxm⟩)
    exact (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have h1 : ContinuousWithinAt (lflow hF n m) (closedBall (0 : E) m ×ˢ Icc (0 : ℝ) n) (x₀, t₀) :=
    hc _ ⟨by rw [mem_closedBall, dist_zero_right]; exact hxm.le, ht₀, htn.le⟩
  have h2 : ContinuousWithinAt (fun p : ℝ × E => lflow hF n m (p.2, p.1)) (Ici 0 ×ˢ univ ∩ V)
      (t₀, x₀) := by
    refine ContinuousWithinAt.comp (f := fun p : ℝ × E => (p.2, p.1)) (x := (t₀, x₀)) h1
      (continuous_snd.prodMk continuous_fst).continuousWithinAt ?_
    rintro ⟨t, x⟩ ⟨⟨ht, -⟩, htV, hxV⟩
    exact ⟨by rw [mem_closedBall, dist_zero_right]; exact hxV.le, ht, htV.le⟩
  rw [continuousWithinAt_inter hV] at h2
  refine h2.congr_of_eventuallyEq ?_ (gflow_eq_lflow hF (by
    rw [mem_closedBall, dist_zero_right]; exact hxm.le) ⟨ht₀, htn.le⟩)
  have : Ici 0 ×ˢ univ ∩ V ∈ 𝓝[Ici 0 ×ˢ univ] (t₀, x₀) := inter_mem_nhdsWithin _ hV
  filter_upwards [this] with p hp
  obtain ⟨⟨hp1, -⟩, hpn, hpm⟩ := hp
  exact gflow_eq_lflow hF (by rw [mem_closedBall, dist_zero_right]; exact hpm.le) ⟨hp1, hpn.le⟩

lemma continuous_gflow (hF : GoodField f G) : Continuous (fun p : ℝ × E => gflow hF p.1 p.2) := by
  have h : (fun p : ℝ × E => gflow hF p.1 p.2) =
      (fun p : ℝ × E => gflow hF p.1 p.2) ∘ (fun p : ℝ × E => (max p.1 0, p.2)) := by
    funext p; simp [gflow_max]
  rw [h]
  exact (continuousOn_gflow hF).comp_continuous ((continuous_fst.max continuous_const).prodMk
    continuous_snd) (fun p => Set.mk_mem_prod (Set.mem_Ici.2 (le_max_right _ _)) (mem_univ _))

lemma gflow_G (hF : GoodField f G) (x : E) {t : ℝ} (ht : 0 ≤ t) : G (gflow hF t x) = G x := by
  have hcont : ContinuousOn (fun s => G (gflow hF s x)) (Icc 0 t) :=
    (hF.hG.continuous.comp ((continuous_gflow hF).comp (continuous_id.prodMk
        continuous_const))).continuousOn
  have h0 := constant_of_has_deriv_right_zero hcont (fun s hs => by
    have h1 := hasDerivWithinAt_gflow hF x hs.1
    have h2 := ((hF.hG.differentiable one_ne_zero) (gflow hF s x)).hasFDerivAt.comp_hasDerivWithinAt
        s h1
    rwa [hF.hcons] at h2)
  rw [h0 t ⟨ht, le_rfl⟩, gflow_zero]

/-- **Uniqueness**: any forward solution is the flow. -/
lemma gflow_unique (hF : GoodField f G) {a b : ℝ} {γ : ℝ → E} (hc : ContinuousOn γ (Icc a b))
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt γ (f (γ s)) (Ici s) s) :
    ∀ s ∈ Icc a b, γ s = gflow hF (s - a) (γ a) := by
  refine ode_unique (γ₂ := fun s => gflow hF (s - a) (γ a)) hF.hf hc hd ?_ ?_ (by simp [sub_self])
  · exact ((continuous_gflow hF).comp ((continuous_id.sub continuous_const).prodMk
      continuous_const)).continuousOn
  · intro s hs
    have h1 := hasDerivWithinAt_gflow hF (γ a) (show 0 ≤ s - a by linarith [hs.1])
    have h2 : HasDerivWithinAt (fun u : ℝ => u - a) 1 (Ici s) s := (hasDerivWithinAt_id s
        _).sub_const a
    have hmaps : MapsTo (fun u : ℝ => u - a) (Ici s) (Ici (s - a)) := fun u hu => Set.mem_Ici.2
        (sub_le_sub_right (Set.mem_Ici.1 hu) a)
    have h3 := HasDerivWithinAt.scomp (g₁ := fun v => gflow hF v (γ a)) (h := fun u : ℝ => u - a)
      (t' := Ici (s - a)) s h1 h2 hmaps
    rw [one_smul] at h3
    exact h3

lemma gflow_add (hF : GoodField f G) (x : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gflow hF (s + t) x = gflow hF t (gflow hF s x) := by
  have := gflow_unique hF (a := s) (b := s + t) (γ := fun u => gflow hF u x)
    ((continuous_gflow hF).comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun u hu => hasDerivWithinAt_gflow hF x (hs.trans hu.1)) (s + t) ⟨by linarith, le_rfl⟩
  simpa using this

/-- Solutions with derivative on an open interval are the flow (endpoint by continuity). -/
lemma gflow_unique_Ioo (hF : GoodField f G) {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E}
    (hc : ContinuousOn γ (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt γ (f (γ s)) s) :
    ∀ t ∈ Icc a b, γ t = gflow hF (t - a) (γ a) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | hat
  · subst h; simp
  -- for `c ∈ (a, t)`, uniqueness from `c`
  have hc' : ∀ c ∈ Ioo a t, γ t = gflow hF (t - c) (γ c) := by
    intro c hct
    have := gflow_unique hF (a := c) (b := t) (γ := γ) (hc.mono (Icc_subset_Icc hct.1.le ht.2))
      (fun s hs => (hd s ⟨hct.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt) t
      ⟨hct.2.le, le_rfl⟩
    exact this
  have hγ : Tendsto γ (𝓝[>] a) (𝓝 (γ a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hat]
    exact (hc a ⟨le_rfl, hab⟩).tendsto.mono_left (nhdsWithin_mono _
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
  have hlim : Tendsto (fun c => gflow hF (t - c) (γ c)) (𝓝[>] a) (𝓝 (gflow hF (t - a) (γ a))) := by
    have h0 : Tendsto (fun c : ℝ => t - c) (𝓝[>] a) (𝓝 (t - a)) :=
      ((continuous_const.sub continuous_id).tendsto a).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun c => (t - c, γ c)) (𝓝[>] a) (𝓝 (t - a, γ a)) := h0.prodMk_nhds hγ
    have h2 := ((continuous_gflow hF).tendsto (t - a, γ a)).comp h1
    exact h2
  have hev : ∀ᶠ c in 𝓝[>] a, gflow hF (t - c) (γ c) = γ t := by
    filter_upwards [Ioo_mem_nhdsGT hat] with c hc'' using (hc' c hc'').symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun c h => h.symm)) hlim

/-- **Uniqueness with finitely many exceptional times.** -/
lemma gflow_unique_finset (hF : GoodField f G) (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ∀ {γ : ℝ → E}, ContinuousOn γ (Icc a b) →
      (∀ s ∈ Ioo a b, s ∉ S → HasDerivAt γ (f (γ s)) s) →
      ∀ t ∈ Icc a b, γ t = gflow hF (t - a) (γ a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab γ hc hd
    exact gflow_unique_Ioo hF hab hc (fun s hs => hd s hs (Finset.notMem_empty s))
  | insert e S he ih =>
    intro a b hab γ hc hd
    by_cases hea : e ∈ Ioo a b
    · have h1 := ih hea.1.le (hc.mono (Icc_subset_Icc_right hea.2.le))
        (fun s hs hsS => hd s ⟨hs.1, hs.2.trans hea.2⟩ (by
          rw [Finset.mem_insert, not_or]; exact ⟨hs.2.ne, hsS⟩))
      have h2 := ih hea.2.le (hc.mono (Icc_subset_Icc_left hea.1.le))
        (fun s hs hsS => hd s ⟨hea.1.trans hs.1, hs.2⟩ (by
          rw [Finset.mem_insert, not_or]; exact ⟨hs.1.ne', hsS⟩))
      intro t ht
      by_cases hte : t ≤ e
      · exact h1 t ⟨ht.1, hte⟩
      · rw [h2 t ⟨le_of_lt (not_le.1 hte), ht.2⟩, h1 e ⟨hea.1.le, le_rfl⟩,
          ← gflow_add hF _ (by linarith [hea.1]) (by linarith [not_le.1 hte])]
        congr 1; ring
    · exact ih hab hc (fun s hs hsS => hd s hs (by
        rw [Finset.mem_insert, not_or]; exact ⟨fun h => hea (h ▸ hs), hsS⟩))

end Flow

end B1

section B2

open MeasureTheory Filter Set Metric
open scoped NNReal Topology
/-! ## Lotka–Volterra field in log coordinates -/

/-- `φ(s) = eˢ - 1 - s`. -/
noncomputable def phi (s : ℝ) : ℝ := Real.exp s - 1 - s

lemma phi_nonneg (s : ℝ) : 0 ≤ phi s := by
  unfold phi; linarith [Real.add_one_le_exp s]

lemma abs_le_phi_add_two (s : ℝ) : |s| ≤ phi s + 2 := by
  unfold phi
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have := Real.quadratic_le_exp_of_nonneg hs
    nlinarith
  · rw [abs_of_nonpos hs]
    linarith [Real.exp_pos s]

lemma hasDerivAt_phi (s : ℝ) : HasDerivAt phi (Real.exp s - 1) s := by
  unfold phi
  exact ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)

/-- Lotka–Volterra field in log coordinates `u = log (x / p)`, `v = log (y / q)`. -/
noncomputable def lvf (α β : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (α * (1 - Real.exp w.2), β * (Real.exp w.1 - 1))

/-- Its first integral. -/
noncomputable def lvG (α β : ℝ) (w : ℝ × ℝ) : ℝ := β * phi w.1 + α * phi w.2

lemma hasFDerivAt_lvG (α β : ℝ) (w : ℝ × ℝ) :
    HasFDerivAt (lvG α β) ((β * (Real.exp w.1 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (α * (Real.exp w.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => phi w.1) ((Real.exp w.1 - 1) • ContinuousLinearMap.fst ℝ ℝ
      ℝ) w :=
    (hasDerivAt_phi w.1).comp_hasFDerivAt w (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => phi w.2) ((Real.exp w.2 - 1) • ContinuousLinearMap.snd ℝ ℝ
      ℝ) w :=
    (hasDerivAt_phi w.2).comp_hasFDerivAt w (hasFDerivAt_snd)
  have := (h1.const_smul β).add (h2.const_smul α)
  convert this using 1
  · ext; simp [lvG, smul_eq_mul]
  · rw [smul_smul, smul_smul]

lemma goodField_lv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : GoodField (lvf α β) (lvG α β) where
  hf := by unfold lvf; fun_prop
  hG := by unfold lvG phi; fun_prop
  hcons := by
    intro w
    rw [(hasFDerivAt_lvG α β w).fderiv]
    simp [lvf]
    ring
  hcoer := by
    intro c
    refine (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := max (c / β + 2) (c / α + 2))).subset ?_
    intro w hw
    simp only [Set.mem_ofPred_eq, lvG] at hw
    have hu : β * phi w.1 ≤ c := by nlinarith [phi_nonneg w.2]
    have hv : α * phi w.2 ≤ c := by nlinarith [phi_nonneg w.1]
    have hu' : phi w.1 ≤ c / β := by rw [le_div_iff₀ hβ]; linarith
    have hv' : phi w.2 ≤ c / α := by rw [le_div_iff₀ hα]; linarith
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le_max (by linarith [abs_le_phi_add_two w.1]) (by linarith [abs_le_phi_add_two w.2])

/-! ## The switched path -/

section Switched

variable {E : Type*}

/-- Positions at the jump times. -/
def zpos (fl : Fin 2 → ℝ → E → E) (w : E) (i : Fin 2) (h : ℕ → ℝ) : ℕ → E
  | 0 => w
  | n + 1 => fl (st i n) (h n) (zpos fl w i h n)

/-- The switched path driven by holding times `h` from `(w, i)`. -/
noncomputable def swPath (fl : Fin 2 → ℝ → E → E) (w : E) (i : Fin 2) (h : ℕ → ℝ) (t : ℝ) : E :=
  fl (st i (cnt h t)) (t - jt h (cnt h t)) (zpos fl w i h (cnt h t))

lemma swPath_of_mem {fl : Fin 2 → ℝ → E → E} {w : E} {i : Fin 2} {h : ℕ → ℝ} (hg : h ∈ Good)
    {n : ℕ} {t : ℝ} (h1 : jt h n ≤ t) (h2 : t < jt h (n + 1)) :
    swPath fl w i h t = fl (st i n) (t - jt h n) (zpos fl w i h n) := by
  have : cnt h t = n := (cnt_eq_iff hg (le_trans (jt_nonneg hg n) h1) n).2 ⟨h1, h2⟩
  simp only [swPath, this]

end Switched

section Ident

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Identification of a solution path with the switched path.** -/
theorem eq_swPath {F : Fin 2 → E → E} {Gs : Fin 2 → E → ℝ} (hF : ∀ j, GoodField (F j) (Gs j))
    {W : ℝ → E} {i : Fin 2} {h : ℕ → ℝ} (hg : h ∈ Good)
    (hWc : ContinuousOn W (Ici 0))
    (hWd : ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J →
      HasDerivAt W (F (chain i h t) (W t)) t) :
    ∀ t, 0 ≤ t → W t = swPath (fun j => gflow (hF j)) (W 0) i h t := by
  set fl : Fin 2 → ℝ → E → E := fun j => gflow (hF j)
  have key : ∀ n, W (jt h n) = zpos fl (W 0) i h n ∧
      ∀ t ∈ Icc (jt h n) (jt h (n + 1)), W t = fl (st i n) (t - jt h n) (W (jt h n)) := by
    have hseg : ∀ n, ∀ t ∈ Icc (jt h n) (jt h (n + 1)),
        W t = fl (st i n) (t - jt h n) (W (jt h n)) := by
      intro n
      obtain ⟨J, hJ⟩ := hWd (jt h (n + 1)) (jt_nonneg hg _)
      refine gflow_unique_finset (hF (st i n)) J ((jt_strictMono hg) (Nat.lt_succ_self n)).le
        (hWc.mono fun s hs => le_trans (jt_nonneg hg n) hs.1) ?_
      intro s hs hsJ
      have hc : cnt h s = n := (cnt_eq_iff hg (le_trans (jt_nonneg hg n) hs.1.le) n).2
        ⟨hs.1.le, hs.2⟩
      have := hJ s ⟨le_trans (jt_nonneg hg n) hs.1.le, hs.2.le⟩ hsJ
      rwa [chain, hc] at this
    intro n
    refine ⟨?_, hseg n⟩
    induction n with
    | zero => simp [zpos]
    | succ n ih =>
      rw [hseg n (jt h (n + 1)) ⟨((jt_strictMono hg) (Nat.lt_succ_self n)).le, le_rfl⟩, ih, jt_succ]
      simp [zpos, fl]
  intro t ht
  set n := cnt h t
  have h1 := jt_cnt_le hg ht
  have h2 := lt_jt_cnt hg ht
  rw [swPath_of_mem hg h1 h2, (key n).2 t ⟨h1, h2.le⟩, (key n).1]

end Ident

end B2

section B3

open MeasureTheory Filter Set Metric
open scoped NNReal Topology
open WantedExt.Biology.SwitchingLotkaVolterraWanted
variable (p : Params)

/-- Equilibrium coordinates. -/
noncomputable def eP : ℝ := p.c 0 / p.d 0
noncomputable def eQ : ℝ := p.a 0 / p.b 0

lemma eP_pos : 0 < eP p := div_pos (p.c_pos 0) (p.d_pos 0)
lemma eQ_pos : 0 < eQ p := div_pos (p.a_pos 0) (p.b_pos 0)

lemma a_eq (j : Fin 2) : p.a j = p.b j * eQ p := by
  have key : p.a j / p.b j = eQ p := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rfl
    · exact p.common.2.symm
  rw [← key]; field_simp [(p.b_pos j).ne']

lemma c_eq (j : Fin 2) : p.c j = p.d j * eP p := by
  have key : p.c j / p.d j = eP p := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rfl
    · exact p.common.1.symm
  rw [← key]; field_simp [(p.d_pos j).ne']

lemma equilibrium_eq : p.equilibrium = (eP p, eQ p) := rfl

/-- Log-coordinate rates. -/
noncomputable def lα (j : Fin 2) : ℝ := p.b j * eQ p
noncomputable def lβ (j : Fin 2) : ℝ := p.d j * eP p

lemma lα_pos (j : Fin 2) : 0 < lα p j := mul_pos (p.b_pos j) (eQ_pos p)
lemma lβ_pos (j : Fin 2) : 0 < lβ p j := mul_pos (p.d_pos j) (eP_pos p)

/-- Log coordinates and back. -/
noncomputable def logc (z : ℝ × ℝ) : ℝ × ℝ := (Real.log (z.1 / eP p), Real.log (z.2 / eQ p))
noncomputable def expc (w : ℝ × ℝ) : ℝ × ℝ := (eP p * Real.exp w.1, eQ p * Real.exp w.2)

lemma expc_logc {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) : expc p (logc p z) = z := by
  have hP := eP_pos p
  have hQ := eQ_pos p
  simp only [expc, logc]
  rw [Real.exp_log (div_pos h1 hP), Real.exp_log (div_pos h2 hQ)]
  ext <;> field_simp

lemma goodField_lvp (j : Fin 2) : GoodField (lvf (lα p j) (lβ p j)) (lvG (lα p j) (lβ p j)) :=
  goodField_lv (lα_pos p j) (lβ_pos p j)

/-- The flows in log coordinates. -/
noncomputable def flL : Fin 2 → ℝ → ℝ × ℝ → ℝ × ℝ := fun j => gflow (goodField_lvp p j)

/-- Chain rule into log coordinates. -/
lemma hasDerivAt_logc {X : ℝ → ℝ × ℝ} {t : ℝ} {j : Fin 2}
    (hX : HasDerivAt X (p.field j (X t)) t) (h1 : 0 < (X t).1) (h2 : 0 < (X t).2) :
    HasDerivAt (fun s => logc p (X s)) (lvf (lα p j) (lβ p j) (logc p (X t))) t := by
  have hP := eP_pos p
  have hQ := eQ_pos p
  have hx : HasDerivAt (fun s => (X s).1) (p.field j (X t)).1 t := hX.fst
  have hy : HasDerivAt (fun s => (X s).2) (p.field j (X t)).2 t := hX.snd
  have hu := ((hx.div_const (eP p)).log (div_pos h1 hP).ne')
  have hv := ((hy.div_const (eQ p)).log (div_pos h2 hQ).ne')
  refine (hu.prodMk hv).congr_deriv ?_
  simp only [lvf, logc, Params.field, lα, lβ]
  rw [Real.exp_log (div_pos h1 hP), Real.exp_log (div_pos h2 hQ), a_eq p j, c_eq p j]
  ext
  · field_simp
  · field_simp; ring

lemma transProb_eq : p.transProb = tp p.k := rfl

lemma continuousOn_logc : ContinuousOn (logc p) {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  have hP := eP_pos p
  have hQ := eQ_pos p
  apply ContinuousOn.prodMk
  · exact ((continuous_fst.div_const _).continuousOn).log fun z hz => (div_pos hz.1 hP).ne'
  · exact ((continuous_snd.div_const _).continuousOn).log fun z hz => (div_pos hz.2 hQ).ne'

/-- **Representation of the process** as the switched path driven by holding times whose law is
the reference product law. -/
theorem process_repr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ → ℝ × ℝ) (I : Ω → ℝ → Fin 2) (hImeas : Measurable (Function.uncurry I))
    (x : ℝ × ℝ) (i : Fin 2)
    (hinit : ∀ᵐ ω ∂μ, X ω 0 = x ∧ I ω 0 = i)
    (hpos : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t → 0 < (X ω t).1 ∧ 0 < (X ω t).2)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (X ω) (Set.Ici 0))
    (hjumps : ∀ᵐ ω ∂μ, ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ J →
      ContinuousAt (I ω) t)
    (hode : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t → ContinuousAt (I ω) t →
      HasDerivAt (X ω) (p.field (I ω t) (X ω t)) t)
    (hswitch : ∀ (t : ℕ → ℝ), StrictMono t → 0 ≤ t 0 → ∀ (s : ℕ → Fin 2), ∀ n : ℕ,
      μ.real {ω | ∀ j ≤ n, I ω (t j) = s j} =
        p.transProb i (s 0) (t 0) * ∏ j ∈ Finset.range n, p.transProb (s j) (s (j + 1)) (t (j + 1) -
            t j)) :
    ∃ H : Ω → ℕ → ℝ, Measurable H ∧ μ.map H = refMeasure p.k i ∧
      ∀ᵐ ω ∂μ, H ω ∈ Good ∧ ∀ t, 0 ≤ t → X ω t = expc p (swPath (flL p) (logc p x) i (H ω) t) := by
  obtain ⟨H, hHm, hHlaw, hHae⟩ := holding_times μ I hImeas p.k_pos i
    (fun t ht ht0 s n => by rw [hswitch t ht ht0 s n, transProb_eq]; rfl) hjumps
  refine ⟨H, hHm, hHlaw, ?_⟩
  filter_upwards [hHae, hinit, hpos, hcont, hjumps, hode] with ω hH hin hp hc hj hd
  refine ⟨hH.1, ?_⟩
  set W : ℝ → ℝ × ℝ := fun t => logc p (X ω t) with hWdef
  have hWc : ContinuousOn W (Ici 0) :=
    (continuousOn_logc p).comp hc (fun t ht => hp t ht)
  have hWd : ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J →
      HasDerivAt W (lvf (lα p (chain i (H ω) t)) (lβ p (chain i (H ω) t)) (W t)) t := by
    classical
    intro T hT
    obtain ⟨J1, hJ1⟩ := hj T hT
    obtain ⟨J2, hJ2⟩ := hH.2 T hT
    refine ⟨J1 ∪ J2, fun t ht htJ => ?_⟩
    rw [Finset.mem_union, not_or] at htJ
    have hcI := hJ1 t ht htJ.1
    have hIc := hJ2 t ht htJ.2
    have hder := hd t ht.1 hcI
    rw [hIc] at hder
    exact hasDerivAt_logc p hder (hp t ht.1).1 (hp t ht.1).2
  have := eq_swPath (fun j => goodField_lvp p j) hH.1 hWc hWd
  intro t ht
  have h1 := this t ht
  simp only [hWdef, hin.1] at h1
  rw [← expc_logc p (hp t ht).1 (hp t ht).2, h1]
  rfl

end B3

section P1L

open MeasureTheory Filter Set
open scoped ENNReal Topology
/-! # Linear cycle products: elementary positivity of the growth rate -/

/-- Euclidean norm on `ℝ × ℝ`. -/
noncomputable def en (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

/-- `2 × 2` real matrices. -/
structure M2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace M2

/-- Action on vectors. -/
def act (A : M2) (z : ℝ × ℝ) : ℝ × ℝ := (A.a * z.1 + A.b * z.2, A.c * z.1 + A.d * z.2)

/-- Product (`A` after `B`). -/
def mul (A B : M2) : M2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

/-- Identity. -/
def one : M2 := ⟨1, 0, 0, 1⟩

/-- Determinant. -/
def det (A : M2) : ℝ := A.a * A.d - A.b * A.c

/-- Adjugate (the inverse when `det = 1`). -/
def adj (A : M2) : M2 := ⟨A.d, -A.b, -A.c, A.a⟩

/-- A crude operator bound. -/
def bnd (A : M2) : ℝ := |A.a| + |A.b| + |A.c| + |A.d|

lemma act_mul (A B : M2) (z : ℝ × ℝ) : (A.mul B).act z = A.act (B.act z) := by
  simp only [act, mul]; ext <;> ring

@[simp] lemma act_one (z : ℝ × ℝ) : one.act z = z := by simp [act, one]

lemma det_mul (A B : M2) : (A.mul B).det = A.det * B.det := by
  simp only [det, mul]; ring

lemma act_adj {A : M2} (hA : A.det = 1) (z : ℝ × ℝ) : A.adj.act (A.act z) = z := by
  simp only [adj, act, det] at *
  ext
  · simp only; linear_combination z.1 * hA
  · simp only; linear_combination z.2 * hA

lemma bnd_nonneg (A : M2) : 0 ≤ A.bnd := by unfold bnd; positivity

end M2

lemma en_nonneg (z : ℝ × ℝ) : 0 ≤ en z := Real.sqrt_nonneg _

lemma en_sq (z : ℝ × ℝ) : en z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [en, Real.sq_sqrt (by positivity)]

lemma en_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < en z := by
  apply Real.sqrt_pos.2
  by_contra h
  push Not at h
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact hz (Prod.ext h1 h2)

lemma abs_le_en_fst (z : ℝ × ℝ) : |z.1| ≤ en z := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])

lemma abs_le_en_snd (z : ℝ × ℝ) : |z.2| ≤ en z := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1])

lemma en_act_le (A : M2) (z : ℝ × ℝ) : en (A.act z) ≤ A.bnd * en z := by
  have h1 := abs_le_en_fst z
  have h2 := abs_le_en_snd z
  have hb := M2.bnd_nonneg A
  have hen := en_nonneg z
  have e1 : |A.a * z.1 + A.b * z.2| ≤ (|A.a| + |A.b|) * en z := by
    calc |A.a * z.1 + A.b * z.2| ≤ |A.a| * |z.1| + |A.b| * |z.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (|A.a| + |A.b|) * en z := by nlinarith [abs_nonneg A.a, abs_nonneg A.b]
  have e2 : |A.c * z.1 + A.d * z.2| ≤ (|A.c| + |A.d|) * en z := by
    calc |A.c * z.1 + A.d * z.2| ≤ |A.c| * |z.1| + |A.d| * |z.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (|A.c| + |A.d|) * en z := by nlinarith [abs_nonneg A.c, abs_nonneg A.d]
  have s1 : (A.a * z.1 + A.b * z.2) ^ 2 ≤ ((|A.a| + |A.b|) * en z) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
  have s2 : (A.c * z.1 + A.d * z.2) ^ 2 ≤ ((|A.c| + |A.d|) * en z) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
  have hX : 0 ≤ (|A.a| + |A.b|) * en z := by positivity
  have hY : 0 ≤ (|A.c| + |A.d|) * en z := by positivity
  have s3 : ((|A.a| + |A.b|) * en z) ^ 2 + ((|A.c| + |A.d|) * en z) ^ 2 ≤ (A.bnd * en z) ^ 2 := by
    have : A.bnd * en z = (|A.a| + |A.b|) * en z + (|A.c| + |A.d|) * en z := by
      simp only [M2.bnd]; ring
    rw [this]; nlinarith [mul_nonneg hX hY]
  calc en (A.act z) = Real.sqrt ((A.a * z.1 + A.b * z.2) ^ 2 + (A.c * z.1 + A.d * z.2) ^ 2) := rfl
    _ ≤ Real.sqrt ((A.bnd * en z) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = A.bnd * en z := Real.sqrt_sq (by positivity)

/-- Lower bound through the adjugate for `det = 1`. -/
lemma en_act_ge {A : M2} (hA : A.det = 1) (z : ℝ × ℝ) : en z ≤ A.adj.bnd * en (A.act z) := by
  have := en_act_le A.adj (A.act z)
  rwa [M2.act_adj hA] at this

/-- **Hadamard / Lagrange.** -/
lemma en_mul_en_ge (A : M2) (x y : ℝ × ℝ) :
    |A.det * (x.1 * y.2 - x.2 * y.1)| ≤ en (A.act x) * en (A.act y) := by
  simp only [en]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  simp only [M2.act, M2.det]
  nlinarith [sq_nonneg ((A.a * x.1 + A.b * x.2) * (A.a * y.1 + A.b * y.2) +
    (A.c * x.1 + A.d * x.2) * (A.c * y.1 + A.d * y.2))]

/-- Unit vector at angle `φ`. -/
noncomputable def uvec (φ : ℝ) : ℝ × ℝ := (Real.cos φ, Real.sin φ)

lemma en_uvec (φ : ℝ) : en (uvec φ) = 1 := by
  simp [en, uvec, Real.cos_sq_add_sin_sq]

lemma uvec_ne_zero (φ : ℝ) : uvec φ ≠ 0 := by
  intro h
  have := en_uvec φ
  rw [h] at this
  simp [en] at this

/-- Rotation. -/
noncomputable def rot (θ : ℝ) : M2 := ⟨Real.cos θ, -Real.sin θ, Real.sin θ, Real.cos θ⟩

lemma rot_act_uvec (θ φ : ℝ) : (rot θ).act (uvec φ) = uvec (φ + θ) := by
  simp only [rot, M2.act, uvec, Real.cos_add, Real.sin_add]
  ext <;> ring

lemma det_rot (θ : ℝ) : (rot θ).det = 1 := by
  simp [rot, M2.det]; nlinarith [Real.cos_sq_add_sin_sq θ]

lemma en_act_ne_zero {A : M2} (hA : A.det = 1) {z : ℝ × ℝ} (hz : z ≠ 0) : A.act z ≠ 0 := by
  intro h
  apply hz
  rw [← M2.act_adj hA z, h]
  simp [M2.act]

lemma continuous_en : Continuous en := by
  unfold en; fun_prop

lemma continuous_uvec : Continuous uvec := by
  unfold uvec; fun_prop

lemma continuous_act (A : M2) : Continuous A.act := by
  unfold M2.act; fun_prop

lemma uvec_add_two_pi (φ : ℝ) : uvec (φ + 2 * Real.pi) = uvec φ := by
  simp [uvec]

/-- `log |A u_φ|`. -/
noncomputable def logen (A : M2) (φ : ℝ) : ℝ := Real.log (en (A.act (uvec φ)))

lemma continuous_logen {A : M2} (hA : A.det = 1) : Continuous (logen A) := by
  unfold logen
  exact Continuous.log (continuous_en.comp ((continuous_act A).comp continuous_uvec))
    (fun φ => (en_pos (en_act_ne_zero hA (uvec_ne_zero φ))).ne')

lemma periodic_logen (A : M2) : Function.Periodic (logen A) (2 * Real.pi) := by
  intro φ; simp [logen, uvec_add_two_pi]

/-- Uniform average of `log |A u|` over unit vectors. -/
noncomputable def ell (A : M2) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), logen A φ

lemma integral_shift_logen (A : M2) (c : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), logen A (φ + c) = ∫ φ in (0 : ℝ)..(2 * Real.pi), logen A φ := by
  rw [intervalIntegral.integral_comp_add_right (logen A) c]
  have := (periodic_logen A).intervalIntegral_add_eq (0 + c) 0
  simpa [add_comm] using this

lemma uvec_add_pi_div_two (φ : ℝ) : uvec (φ + Real.pi / 2) = (-Real.sin φ, Real.cos φ) := by
  simp [uvec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma logen_pair_nonneg {A : M2} (hA : A.det = 1) (φ : ℝ) :
    0 ≤ logen A φ + logen A (φ + Real.pi / 2) := by
  unfold logen
  rw [← Real.log_mul (en_pos (en_act_ne_zero hA (uvec_ne_zero φ))).ne'
    (en_pos (en_act_ne_zero hA (uvec_ne_zero _))).ne']
  apply Real.log_nonneg
  have := en_mul_en_ge A (uvec φ) (uvec (φ + Real.pi / 2))
  rw [uvec_add_pi_div_two, hA] at this
  simp only [uvec] at this
  rw [show Real.cos φ * Real.cos φ - Real.sin φ * -Real.sin φ = 1 by
    nlinarith [Real.cos_sq_add_sin_sq φ]] at this
  rw [uvec_add_pi_div_two]
  simpa [uvec] using this

lemma ell_nonneg {A : M2} (hA : A.det = 1) : 0 ≤ ell A := by
  have hc := continuous_logen hA
  have h1 : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (logen A φ + logen A (φ + Real.pi / 2)) :=
    intervalIntegral.integral_nonneg (by positivity) (fun φ _ => logen_pair_nonneg hA φ)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous fun φ => logen A (φ + Real.pi / 2) from
      hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _), integral_shift_logen]
          at h1
  unfold ell
  have : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), logen A φ := by linarith
  positivity

/-! ## The uniform part of a wrapped exponential angle -/

/-- Renewal identity for a periodic integrand. -/
lemma lintegral_expDist_periodic {k τ : ℝ} (hτ : 0 < τ) (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (hper : ∀ x, F (x + τ) = F x) :
    ∫⁻ x, F x ∂expDist k = (∫⁻ x in Ioc 0 τ, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x) +
      ENNReal.ofReal (Real.exp (-(k * τ))) * ∫⁻ x, F x ∂expDist k := by
  have hsplit : ∫⁻ x, F x ∂expDist k = ∫⁻ x, (Iic τ).indicator F x ∂expDist k +
      ∫⁻ x, (Ioi τ).indicator F x ∂expDist k := by
    rw [← lintegral_add_left (hF.indicator measurableSet_Iic)]
    congr 1; ext x
    by_cases hx : x ≤ τ
    · simp [Set.indicator_of_mem (show x ∈ Iic τ from hx),
        Set.indicator_of_notMem (show x ∉ Ioi τ by simpa using hx)]
    · simp [Set.indicator_of_notMem (show x ∉ Iic τ from hx),
        Set.indicator_of_mem (show x ∈ Ioi τ by simpa using not_le.1 hx)]
  have h2 : ∫⁻ x, (Ioi τ).indicator F x ∂expDist k =
      ENNReal.ofReal (Real.exp (-(k * τ))) * ∫⁻ x, F x ∂expDist k := by
    rw [← lintegral_expDist_shift hτ.le F hF]
    congr 1; ext x
    by_cases hx : x ∈ Ioi τ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have := hper (x - τ); rw [sub_add_cancel] at this; exact this
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have h1 : ∫⁻ x, (Iic τ).indicator F x ∂expDist k =
      ∫⁻ x in Ioc 0 τ, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x := by
    rw [lintegral_expDist _ (hF.indicator measurableSet_Iic), ← lintegral_indicator
        measurableSet_Ici,
      ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      have : (volume : Measure ℝ) {0} = 0 := measure_singleton 0
      exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun x hx => by simpa using hx
    filter_upwards [h0] with x hx0
    by_cases hx : 0 ≤ x
    · by_cases hxτ : x ≤ τ
      · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx),
          Set.indicator_of_mem (show x ∈ Ioc 0 τ from ⟨hpos, hxτ⟩),
          Set.indicator_of_mem (show x ∈ Iic τ from hxτ)]
      · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx),
          Set.indicator_of_notMem (show x ∉ Ioc 0 τ from fun h => hxτ h.2),
          Set.indicator_of_notMem (show x ∉ Iic τ from hxτ), mul_zero]
    · rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx),
        Set.indicator_of_notMem (show x ∉ Ioc 0 τ from fun h => hx h.1.le)]
  conv_lhs => rw [hsplit]
  rw [h1, h2]

/-- Lower bound by the uniform average. -/
lemma lintegral_expDist_periodic_ge {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hper : ∀ x, F (x + τ) = F x) :
    ENNReal.ofReal (k * Real.exp (-(k * τ)) / (1 - Real.exp (-(k * τ)))) * ∫⁻ x in Ioc 0 τ, F x ≤
      ∫⁻ x, F x ∂expDist k := by
  set I := ∫⁻ x, F x ∂expDist k
  set q := Real.exp (-(k * τ))
  have hq1 : q < 1 := (Real.exp_lt_exp.2 (show -(k * τ) < 0 by nlinarith)).trans_eq Real.exp_zero
  have hq0 : 0 < q := Real.exp_pos _
  have hren := lintegral_expDist_periodic (k := k) hτ F hF hper
  have hJ : ENNReal.ofReal (k * q) * ∫⁻ x in Ioc 0 τ, F x ≤
      ∫⁻ x in Ioc 0 τ, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x := by
    rw [← lintegral_const_mul _ hF]
    apply setLIntegral_mono' measurableSet_Ioc
    intro x hx
    gcongr
    exact Real.exp_le_exp.2 (by nlinarith [hx.2])
  by_cases hI : I = ⊤
  · rw [hI]; exact le_top
  -- `I (1 - q) = J`
  have hIJ : I = (∫⁻ x in Ioc 0 τ, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x) +
      ENNReal.ofReal q * I := hren
  have hfinJ : ∫⁻ x in Ioc 0 τ, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x ≠ ⊤ := by
    intro h; rw [h, top_add] at hIJ; exact hI hIJ
  have hreal : I.toReal = (∫⁻ x in Ioc 0 τ, ENNReal.ofReal (k * Real.exp (-(k * x))) * F x).toReal +
      q * I.toReal := by
    conv_lhs => rw [hIJ]
    rw [ENNReal.toReal_add hfinJ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq0.le]
  have hfinF : ∫⁻ x in Ioc 0 τ, F x ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)] at hJ
    exact hfinJ (top_le_iff.1 hJ)
  rw [← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_toReal hfinF, ← ENNReal.ofReal_mul (by
    apply div_nonneg (by positivity) (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  have hJ' := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinF) hfinJ).2 hJ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hJ'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Weight of the uniform part of the angle `c · Exp(k)` modulo `2π`. -/
noncomputable def pS (k c : ℝ) : ℝ :=
  k * (2 * Real.pi / c) * Real.exp (-(k * (2 * Real.pi / c))) / (1 - Real.exp (-(k * (2 * Real.pi /
      c))))

lemma pS_pos {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : 0 < pS k c := by
  unfold pS
  have hy : 0 < k * (2 * Real.pi / c) := by positivity
  have h1 : Real.exp (-(k * (2 * Real.pi / c))) < 1 :=
    (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  apply div_pos (by positivity) (by linarith)

lemma pS_le_one {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : pS k c ≤ 1 := by
  unfold pS
  set y := k * (2 * Real.pi / c)
  have hy : 0 < y := by positivity
  have h1 : Real.exp (-y) < 1 := (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  rw [div_le_one (by linarith)]
  -- `y e^{-y} ≤ 1 - e^{-y}` iff `y + 1 ≤ e^y`
  have h2 := Real.add_one_le_exp y
  have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-y) := Real.exp_pos _
  nlinarith

lemma integrable_of_bdd {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Measurable f)
    {m B : ℝ} (hlow : ∀ x, m ≤ f x) (hup : ∀ x, f x ≤ B) : Integrable f μ := by
  refine Integrable.mono' (g := fun _ => max |m| |B|) (integrable_const _) hf.aestronglyMeasurable
      ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le m; have := le_max_left |m| |B|; linarith [hlow x]
    · have := le_abs_self B; have := le_max_right |m| |B|; linarith [hup x]

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {m B : ℝ} (hlow : ∀ x, m ≤ f x)
    (hup : ∀ x, f x ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by rw [Set.uIoc]; infer_instance
  exact integrable_of_bdd (μ := volume.restrict (Set.uIoc a b)) hf hlow hup

/-- **Spread inequality**: the angle `c · Exp(k)` has a uniform component of weight `pS k c`. -/
theorem spread {k c : ℝ} (hk : 0 < k) (hc : 0 < c) {g : ℝ → ℝ} (hg : Measurable g)
    (hper : Function.Periodic g (2 * Real.pi)) {m B : ℝ} (hlow : ∀ x, m ≤ g x) (hup : ∀ x, g x ≤
        B) :
    pS k c * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) + (1 - pS k c) * m ≤
      ∫ x, g (c * x) ∂expLaw k := by
  set τ := 2 * Real.pi / c with hτdef
  have hτ : 0 < τ := by positivity
  set g' : ℝ → ℝ := fun x => g x - m
  have hg'0 : ∀ x, 0 ≤ g' x := fun x => by simp only [g']; linarith [hlow x]
  have hg'm : Measurable g' := hg.sub_const m
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g' (c * x))
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hg'm.comp (measurable_const.mul
      measurable_id))
  have hFper : ∀ x, F (x + τ) = F x := by
    intro x
    simp only [F, g', hτdef]
    rw [show c * (x + 2 * Real.pi / c) = c * x + 2 * Real.pi by field_simp, hper]
  have hineq := lintegral_expDist_periodic_ge hk hτ F hFm hFper
  have := isProbabilityMeasure_expDist hk
  have hint1 : Integrable (fun x => g' (c * x)) (expDist k) :=
    integrable_of_bdd (hg'm.comp (measurable_const.mul measurable_id)) (fun x => hg'0 _)
      (fun x => show g (c * x) - m ≤ B - m by linarith [hup (c * x)])
  have hint2 : IntegrableOn (fun x => g' (c * x)) (Ioc 0 τ) :=
    (integrable_of_bdd (μ := volume.restrict (Ioc 0 τ)) (hg'm.comp (measurable_const.mul
        measurable_id))
      (fun x => hg'0 _) (fun x => show g (c * x) - m ≤ B - m by linarith [hup (c * x)]))
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall fun x => hg'0 _),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall fun x => hg'0 _),
    ← ENNReal.ofReal_mul (by
      have h1 : Real.exp (-(k * τ)) < 1 := (Real.exp_lt_exp.2 (by nlinarith)).trans_eq Real.exp_zero
      exact div_nonneg (by positivity) (by linarith))] at hineq
  have hineq' := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => hg'0 _)).1 hineq
  -- substitution on `(0, τ]`
  have hsub : ∫ x in Ioc 0 τ, g' (c * x) = c⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g' φ := by
    rw [← intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_comp_mul_left _ hc.ne']
    simp [hτdef, mul_div_cancel₀ _ hc.ne', smul_eq_mul]
  rw [hsub] at hineq'
  have hsplit : ∫ x, g (c * x) ∂expLaw k = ∫ x, g' (c * x) ∂expDist k + m := by
    rw [expLaw_of_pos hk]
    simp only [g']
    rw [integral_sub (hint1.add (integrable_const m) |>.congr (Filter.Eventually.of_forall fun x
        => by
      simp [g'])) (integrable_const m)]
    simp
  have hsplit2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), g' φ = (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) - 2 *
      Real.pi * m := by
    simp only [g']
    rw [intervalIntegral.integral_sub (intervalIntegrable_of_bdd hg hlow hup _ _)
        intervalIntegrable_const]
    simp
  rw [hsplit]
  have hq1 : Real.exp (-(k * τ)) < 1 := (Real.exp_lt_exp.2 (by nlinarith)).trans_eq Real.exp_zero
  have hpS : pS k c = k * Real.exp (-(k * τ)) / (1 - Real.exp (-(k * τ))) * c⁻¹ * (2 * Real.pi) :=
      by
    simp only [pS, hτdef]; field_simp
  rw [hpS]
  rw [hsplit2] at hineq'
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp
  field_simp at hineq'
  nlinarith [hineq']

/-! ## Strict positivity for the switching family -/

lemma integral_pos_of_cont {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hpos : 0 < f x₀) : 0 < ∫ x in a..b, f x := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually (lt_mem_nhds
      hpos))
  set a' := max a (x₀ - δ / 2)
  set b' := min b (x₀ + δ / 2)
  have ha'b' : a' < b' := by
    simp only [a', b']
    apply max_lt (lt_min (hx₀.1.trans hx₀.2) (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2])
        (by linarith))
  have h1 : 0 < ∫ x in a'..b', f x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) _ ha'b'
    intro x hx
    apply hδf
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := hx.1; have := le_max_right a (x₀ - δ / 2); linarith
    · have := hx.2; have := min_le_right b (x₀ + δ / 2); linarith
  calc 0 < ∫ x in a'..b', f x := h1
    _ ≤ ∫ x in a..b, f x := intervalIntegral.integral_mono_interval (le_max_left _ _) ha'b'.le
        (min_le_left _ _) (Filter.Eventually.of_forall fun x => h0 x) (hf.intervalIntegrable _ _)

/-- `D⁻¹ R(b) D` for `D = diag(d₁, d₂)` with `s = d₁ / d₂`. -/
noncomputable def Bm (s b : ℝ) : M2 := ⟨Real.cos b, -(1 / s) * Real.sin b, s * Real.sin b, Real.cos
    b⟩

lemma det_Bm {s : ℝ} (hs : s ≠ 0) (b : ℝ) : (Bm s b).det = 1 := by
  simp only [Bm, M2.det]; field_simp; nlinarith [Real.cos_sq_add_sin_sq b]

lemma logen_le {A : M2} (hA : A.det = 1) (φ : ℝ) : logen A φ ≤ Real.log A.bnd := by
  have hpos := en_pos (en_act_ne_zero hA (uvec_ne_zero φ))
  unfold logen
  apply Real.log_le_log hpos
  have := en_act_le A (uvec φ); rwa [en_uvec, mul_one] at this

lemma continuous_logen_Bm {s : ℝ} (hs : s ≠ 0) :
    Continuous fun p : ℝ × ℝ => logen (Bm s p.1) p.2 := by
  unfold logen
  apply Continuous.log
  · simp only [Bm, M2.act, uvec, en]; fun_prop
  · intro p; exact (en_pos (en_act_ne_zero (det_Bm hs p.1) (uvec_ne_zero p.2))).ne'

lemma continuous_ell_Bm {s : ℝ} (hs : s ≠ 0) : Continuous fun b => ell (Bm s b) := by
  unfold ell
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_logen_Bm hs) _ _)

lemma ell_Bm_pi_div_two_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) : 0 < ell (Bm s (Real.pi / 2)) := by
  have hA := det_Bm hs.ne' (Real.pi / 2)
  have hc := continuous_logen hA
  set A := Bm s (Real.pi / 2)
  have hpair_c : Continuous fun φ => logen A φ + logen A (φ + Real.pi / 2) :=
    hc.add (hc.comp (continuous_id.add continuous_const))
  have hpair_pos : 0 < logen A (Real.pi / 4) + logen A (Real.pi / 4 + Real.pi / 2) := by
    unfold logen
    rw [← Real.log_mul (en_pos (en_act_ne_zero hA (uvec_ne_zero _))).ne'
      (en_pos (en_act_ne_zero hA (uvec_ne_zero _))).ne']
    apply Real.log_pos
    have e1 : en (A.act (uvec (Real.pi / 4))) ^ 2 = (s ^ 4 + 1) / (2 * s ^ 2) := by
      rw [en_sq]
      simp only [A, Bm, M2.act, uvec, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      field_simp
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have e2 : en (A.act (uvec (Real.pi / 4 + Real.pi / 2))) ^ 2 = (s ^ 4 + 1) / (2 * s ^ 2) := by
      rw [en_sq, uvec_add_pi_div_two]
      simp only [A, Bm, M2.act, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      field_simp
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hgt : 1 < (s ^ 4 + 1) / (2 * s ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hne : s ^ 2 ≠ 1 := by
        intro h
        have : (s - 1) * (s + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.1 this with h1 | h1
        · exact hs1 (by linarith)
        · linarith
      have : (s ^ 2 - 1) ^ 2 > 0 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
      nlinarith
    have h1 := en_nonneg (A.act (uvec (Real.pi / 4)))
    have h2 := en_nonneg (A.act (uvec (Real.pi / 4 + Real.pi / 2)))
    nlinarith [mul_nonneg h1 h2]
  have hint : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), (logen A φ + logen A (φ + Real.pi / 2)) :=
    integral_pos_of_cont hpair_c (fun φ => logen_pair_nonneg hA φ)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hpair_pos
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous fun φ => logen A (φ + Real.pi / 2) from
      hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _), integral_shift_logen]
          at hint
  unfold ell
  have : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), logen A φ := by linarith
  positivity

lemma ell_le {A : M2} (hA : A.det = 1) : ell A ≤ Real.log A.bnd := by
  unfold ell
  have hpi : 0 < 2 * Real.pi := by positivity
  have : ∫ φ in (0 : ℝ)..(2 * Real.pi), logen A φ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log A.bnd :=
    intervalIntegral.integral_mono_on hpi.le ((continuous_logen hA).intervalIntegrable _ _)
      intervalIntegrable_const (fun φ _ => logen_le hA φ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpi]
  linarith

lemma bnd_Bm_le {s : ℝ} (hs : 0 < s) (b : ℝ) : (Bm s b).bnd ≤ 2 + 1 / s + s := by
  simp only [M2.bnd, Bm, abs_mul, abs_neg]
  have h1 := Real.abs_cos_le_one b
  have h2 := Real.abs_sin_le_one b
  rw [abs_of_pos (by positivity : 0 < 1 / s), abs_of_pos hs]
  nlinarith [abs_nonneg (Real.sin b), abs_nonneg (Real.cos b), show 0 < 1 / s by positivity]

lemma bnd_pos {A : M2} (hA : A.det = 1) : 0 < A.bnd := by
  have h := en_act_le A (uvec 0)
  rw [en_uvec, mul_one] at h
  exact lt_of_lt_of_le (en_pos (en_act_ne_zero hA (uvec_ne_zero 0))) h

lemma ell_Bm_le {s : ℝ} (hs : 0 < s) (b : ℝ) : ell (Bm s b) ≤ Real.log (2 + 1 / s + s) :=
  (ell_le (det_Bm hs.ne' b)).trans (Real.log_le_log (bnd_pos (det_Bm hs.ne' b)) (bnd_Bm_le hs b))

lemma Bm_periodic (s : ℝ) : Function.Periodic (Bm s) (2 * Real.pi) := by
  intro b; simp [Bm]

/-- The mean of `ell` along the switching family is positive. -/
theorem cEll_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    0 < ∫ x, ell (Bm s (c * x)) ∂expLaw k := by
  have hcont := continuous_ell_Bm hs.ne'
  have havg : 0 < ∫ b in (0 : ℝ)..(2 * Real.pi), ell (Bm s b) :=
    integral_pos_of_cont hcont (fun b => ell_nonneg (det_Bm hs.ne' b))
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (ell_Bm_pi_div_two_pos hs hs1)
  have hsp := spread hk hc hcont.measurable (fun b => by simp only [Bm_periodic s b])
    (fun b => ell_nonneg (det_Bm hs.ne' b)) (ell_Bm_le hs)
  have hp := pS_pos hk hc
  have hp1 := pS_le_one hk hc
  have : 0 < pS k c * ((1 / (2 * Real.pi)) * ∫ b in (0 : ℝ)..(2 * Real.pi), ell (Bm s b)) := by
    positivity
  linarith

/-! ## Uniform angle measure, polar form, measurability -/

/-- Uniform law on `(0, 2π]`. -/
noncomputable def unif : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [sub_zero, div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  simp

lemma integral_unif (f : ℝ → ℝ) :
    ∫ φ, f φ ∂unif = (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
  rw [unif, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity)]

lemma ell_eq (A : M2) : ell A = ∫ φ, logen A φ ∂unif := by
  rw [integral_unif]; rfl

lemma integral_unif_shift {f : ℝ → ℝ} (_hf : Continuous f) (hper : Function.Periodic f (2 *
    Real.pi))
    (c : ℝ) : ∫ φ, f (φ + c) ∂unif = ∫ φ, f φ ∂unif := by
  rw [integral_unif, integral_unif]
  congr 1
  rw [intervalIntegral.integral_comp_add_right f c]
  have := hper.intervalIntegral_add_eq (0 + c) 0
  simpa [add_comm] using this

lemma integral_unif_shift' {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f (2 *
    Real.pi))
    (c : ℝ) : ∫ φ, f (c + φ) ∂unif = ∫ φ, f φ ∂unif := by
  simp_rw [add_comm c]; exact integral_unif_shift hf hper c

/-- Spread inequality in terms of `unif`. -/
theorem spread' {k c : ℝ} (hk : 0 < k) (hc : 0 < c) {g : ℝ → ℝ} (hg : Measurable g)
    (hper : Function.Periodic g (2 * Real.pi)) {m B : ℝ} (hlow : ∀ x, m ≤ g x) (hup : ∀ x, g x ≤
        B) :
    pS k c * ∫ φ, g φ ∂unif + (1 - pS k c) * m ≤ ∫ x, g (c * x) ∂expLaw k := by
  rw [integral_unif]; exact spread hk hc hg hper hlow hup

/-- Polar form. -/
lemma exists_polar {z : ℝ × ℝ} (hz : z ≠ 0) : ∃ ψ, z = en z • uvec ψ := by
  set w : ℂ := ⟨z.1, z.2⟩
  have hw : w ≠ 0 := by
    intro h; apply hz
    have h1 : z.1 = 0 := by simpa [w] using congrArg Complex.re h
    have h2 : z.2 = 0 := by simpa [w] using congrArg Complex.im h
    exact Prod.ext h1 h2
  have hnorm : ‖w‖ = en z := by
    rw [Complex.norm_def, en, Complex.normSq_apply]; congr 1; simp [w]; ring
  refine ⟨Complex.arg w, ?_⟩
  have hc := Complex.cos_arg hw
  have hs := Complex.sin_arg w
  have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, uvec]
    rw [hc, ← hnorm]; field_simp; rfl
  · simp only [Prod.smul_snd, smul_eq_mul, uvec]
    rw [hs, ← hnorm]; field_simp; rfl

lemma M2.act_smul (A : M2) (c : ℝ) (z : ℝ × ℝ) : A.act (c • z) = c • A.act z := by
  simp only [M2.act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]; ext <;> ring

lemma en_smul (c : ℝ) (z : ℝ × ℝ) : en (c • z) = |c| * en z := by
  simp only [en, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]; congr 1; ring

lemma M2.mul_assoc (A B C : M2) : (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [M2.mul]; congr 1 <;> ring

/-- **Rotation decomposition** of `log |P R_a A u_φ|`. -/
lemma logen_mul_rot {A P : M2} (hA : A.det = 1) (hP : P.det = 1) (φ : ℝ) :
    ∃ ψ, ∀ a, logen (P.mul ((rot a).mul A)) φ = logen A φ + logen P (ψ + a) := by
  have hz := en_act_ne_zero hA (uvec_ne_zero φ)
  obtain ⟨ψ, hψ⟩ := exists_polar hz
  refine ⟨ψ, fun a => ?_⟩
  have hpos := en_pos hz
  have key : (P.mul ((rot a).mul A)).act (uvec φ) = en (A.act (uvec φ)) • P.act (uvec (ψ + a)) := by
    rw [M2.act_mul, M2.act_mul, hψ, M2.act_smul, M2.act_smul, rot_act_uvec]
    congr 1
    have := hψ
    rw [← this]
  unfold logen
  rw [key, en_smul, abs_of_pos hpos,
    Real.log_mul hpos.ne' (en_pos (en_act_ne_zero hP (uvec_ne_zero _))).ne']

/-! ## Measurability and bounds for matrix-valued maps -/

/-- Entrywise measurability of an `M2`-valued map. -/
def MeasM2 {α : Type*} [MeasurableSpace α] (F : α → M2) : Prop :=
  Measurable (fun x => (F x).a) ∧ Measurable (fun x => (F x).b) ∧
    Measurable (fun x => (F x).c) ∧ Measurable (fun x => (F x).d)

section MeasM2
variable {α : Type*} [MeasurableSpace α]

lemma MeasM2.const (A : M2) : MeasM2 (fun _ : α => A) :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩

lemma MeasM2.mul {F G : α → M2} (hF : MeasM2 F) (hG : MeasM2 G) :
    MeasM2 (fun x => (F x).mul (G x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  obtain ⟨g1, g2, g3, g4⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M2.mul] <;> fun_prop

lemma measM2_rot {θ : α → ℝ} (hθ : Measurable θ) : MeasM2 (fun x => rot (θ x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rot] <;> fun_prop

lemma measM2_Bm (s : ℝ) {θ : α → ℝ} (hθ : Measurable θ) : MeasM2 (fun x => Bm s (θ x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Bm] <;> fun_prop

lemma measurable_logen_of {F : α → M2} (hF : MeasM2 F) {Φ : α → ℝ} (hΦ : Measurable Φ) :
    Measurable (fun x => logen (F x) (Φ x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  simp only [logen, en, M2.act, uvec]
  fun_prop

end MeasM2

lemma M2.bnd_mul_le (A B : M2) : (A.mul B).bnd ≤ A.bnd * B.bnd := by
  simp only [M2.bnd, M2.mul]
  have := abs_add_le (A.a * B.a) (A.b * B.c)
  have := abs_add_le (A.a * B.b) (A.b * B.d)
  have := abs_add_le (A.c * B.a) (A.d * B.c)
  have := abs_add_le (A.c * B.b) (A.d * B.d)
  simp only [abs_mul] at *
  nlinarith [abs_nonneg A.a, abs_nonneg A.b, abs_nonneg A.c, abs_nonneg A.d,
    abs_nonneg B.a, abs_nonneg B.b, abs_nonneg B.c, abs_nonneg B.d,
    mul_nonneg (abs_nonneg A.a) (abs_nonneg B.a)]

lemma M2.bnd_adj (A : M2) : A.adj.bnd = A.bnd := by
  simp only [M2.bnd, M2.adj, abs_neg]; ring

lemma logen_ge {A : M2} (hA : A.det = 1) (φ : ℝ) : -Real.log A.bnd ≤ logen A φ := by
  have hpos := en_pos (en_act_ne_zero hA (uvec_ne_zero φ))
  have h := en_act_ge hA (uvec φ)
  rw [en_uvec, M2.bnd_adj] at h
  unfold logen
  have hb := bnd_pos hA
  rw [neg_le, ← Real.log_inv]
  apply Real.log_le_log (inv_pos.2 hpos)
  rw [← one_div, div_le_iff₀ hpos]; linarith

lemma abs_logen_le {A : M2} (hA : A.det = 1) (φ : ℝ) : |logen A φ| ≤ Real.log A.bnd :=
  abs_le.2 ⟨logen_ge hA φ, logen_le hA φ⟩

lemma bnd_rot_le (θ : ℝ) : (rot θ).bnd ≤ 4 := by
  simp only [M2.bnd, rot, abs_neg]
  linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]

/-- Integrability of bounded measurable functions. -/
lemma integrable_of_abs_le {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {f : β → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- Bochner version of the first-coordinate split. -/
lemma integral_refMeasure_split (k : Fin 2 → ℝ) (i : Fin 2) {f : (ℕ → ℝ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ h, f h ∂refMeasure k i = ∫ x, ∫ g, f (cons x g) ∂refMeasure k (i + 1) ∂expLaw (k i) := by
  conv_lhs => rw [refMeasure_eq_map_cons]
  rw [integral_map measurable_cons.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (fun p : ℝ × (ℕ → ℝ) => f (cons p.1 p.2))
    (integrable_of_abs_le (hf.comp measurable_cons) (fun p => hC _))

end P1L

section P1Q

open MeasureTheory Filter Set
open scoped ENNReal Topology
/-! # The growth recursion for products of cycle matrices -/

section Cycles

variable (s ωa ωb : ℝ)

/-- One cycle: rotate by `ωa x`, then apply `Bm s (ωb y)`. -/
noncomputable def Mc (x y : ℝ) : M2 := (Bm s (ωb * y)).mul (rot (ωa * x))

/-- Product of `n` cycles driven by `h`. -/
noncomputable def Pm : ℕ → (ℕ → ℝ) → M2
  | 0, _ => M2.one
  | n + 1, h => (Pm n (tail (tail h))).mul (Mc s ωa ωb (h 0) (h 1))

variable {s ωa ωb}

lemma det_Mc (hs : s ≠ 0) (x y : ℝ) : (Mc s ωa ωb x y).det = 1 := by
  rw [Mc, M2.det_mul, det_Bm hs, det_rot, one_mul]

lemma det_Pm (hs : s ≠ 0) : ∀ n h, (Pm s ωa ωb n h).det = 1
  | 0, _ => by simp [Pm, M2.det, M2.one]
  | n + 1, h => by rw [Pm, M2.det_mul, det_Pm hs n, det_Mc hs, one_mul]

/-- Bound for one cycle. -/
noncomputable def KB (s : ℝ) : ℝ := 4 * (2 + 1 / s + s)

lemma bnd_Mc_le (hs : 0 < s) (x y : ℝ) : (Mc s ωa ωb x y).bnd ≤ KB s := by
  rw [Mc, KB]
  refine (M2.bnd_mul_le _ _).trans ?_
  have h1 := bnd_Bm_le hs (ωb * y)
  have h2 := bnd_rot_le (ωa * x)
  have h3 := M2.bnd_nonneg (rot (ωa * x))
  have h4 := M2.bnd_nonneg (Bm s (ωb * y))
  nlinarith

lemma KB_pos (hs : 0 < s) : 0 < KB s := by unfold KB; positivity

lemma bnd_Pm_le (hs : 0 < s) : ∀ n h, (Pm s ωa ωb n h).bnd ≤ 2 * KB s ^ n
  | 0, _ => by simp [Pm, M2.bnd, M2.one]; norm_num
  | n + 1, h => by
    rw [Pm, pow_succ, ← mul_assoc]
    refine (M2.bnd_mul_le _ _).trans ?_
    exact mul_le_mul (bnd_Pm_le hs n _) (bnd_Mc_le hs _ _) (M2.bnd_nonneg _)
      (mul_nonneg zero_le_two (pow_nonneg (KB_pos hs).le _))

lemma measM2_Pm : ∀ n, MeasM2 (fun h : ℕ → ℝ => Pm s ωa ωb n h)
  | 0 => MeasM2.const _
  | n + 1 => by
    have ih := measM2_Pm n
    have htt : Measurable fun h : ℕ → ℝ => tail (tail h) := measurable_tail.comp measurable_tail
    have h1 : MeasM2 (fun h : ℕ → ℝ => Pm s ωa ωb n (tail (tail h))) :=
      ⟨ih.1.comp htt, ih.2.1.comp htt, ih.2.2.1.comp htt, ih.2.2.2.comp htt⟩
    have h2 : MeasM2 (fun h : ℕ → ℝ => Mc s ωa ωb (h 0) (h 1)) :=
      (measM2_Bm s (measurable_const.mul (measurable_pi_apply 1))).mul
        (measM2_rot (measurable_const.mul (measurable_pi_apply 0)))
    exact h1.mul h2

/-- `log bnd` bound for products with an extra factor. -/
lemma abs_logen_Pm_mul_le (hs : 0 < s) {A : M2} (hA : A.det = 1) (n : ℕ) (h : ℕ → ℝ) (φ : ℝ) :
    |logen ((Pm s ωa ωb n h).mul A) φ| ≤ n * Real.log (KB s) + Real.log 2 + Real.log A.bnd := by
  have hdet : ((Pm s ωa ωb n h).mul A).det = 1 := by rw [M2.det_mul, det_Pm hs.ne', hA, one_mul]
  refine (abs_logen_le hdet φ).trans ?_
  have hb1 := bnd_pos (det_Pm (ωa := ωa) (ωb := ωb) hs.ne' n h)
  have hb2 := bnd_pos hA
  calc Real.log ((Pm s ωa ωb n h).mul A).bnd ≤ Real.log ((Pm s ωa ωb n h).bnd * A.bnd) :=
        Real.log_le_log (bnd_pos hdet) (M2.bnd_mul_le _ _)
    _ = Real.log (Pm s ωa ωb n h).bnd + Real.log A.bnd := Real.log_mul hb1.ne' hb2.ne'
    _ ≤ Real.log (2 * KB s ^ n) + Real.log A.bnd := by
        gcongr; exact bnd_Pm_le hs n h
    _ = n * Real.log (KB s) + Real.log 2 + Real.log A.bnd := by
        rw [Real.log_mul (by norm_num) (pow_pos (KB_pos hs) n).ne', Real.log_pow]; ring

end Cycles

lemma fin2_add_one_add_one (i : Fin 2) : i + 1 + 1 = i := by
  fin_cases i <;> rfl

lemma rot_periodic : Function.Periodic rot (2 * Real.pi) := by
  intro θ; simp [rot]

lemma bnd_Bm_rot_mul_le {s : ℝ} (hs : 0 < s) (b a : ℝ) (A : M2) :
    ((Bm s b).mul ((rot a).mul A)).bnd ≤ KB s * A.bnd := by
  refine (M2.bnd_mul_le _ _).trans ?_
  have h1 := bnd_Bm_le hs b
  have h2 : ((rot a).mul A).bnd ≤ 4 * A.bnd :=
    (M2.bnd_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bnd_rot_le a) (M2.bnd_nonneg _))
  have h3 := M2.bnd_nonneg ((rot a).mul A)
  calc (Bm s b).bnd * ((rot a).mul A).bnd ≤ (2 + 1 / s + s) * (4 * A.bnd) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = KB s * A.bnd := by unfold KB; ring

lemma det_Bm_rot_mul {s : ℝ} (hs : s ≠ 0) (b a : ℝ) {A : M2} (hA : A.det = 1) :
    ((Bm s b).mul ((rot a).mul A)).det = 1 := by
  rw [M2.det_mul, M2.det_mul, det_Bm hs, det_rot, hA]; ring

section Recursion

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

/-- Averaged log-growth after `m` cycles, started from `A`. -/
noncomputable def Qf (s ωa ωb : ℝ) (m : ℕ) (A : M2) : ℝ :=
  ∫ h, (∫ φ, logen ((Pm s ωa ωb m h).mul A) φ ∂unif) ∂refMeasure k i

lemma measurable_inner (m : ℕ) {A : M2} :
    Measurable fun h : ℕ → ℝ => ∫ φ, logen ((Pm s ωa ωb m h).mul A) φ ∂unif := by
  have hm : Measurable fun q : (ℕ → ℝ) × ℝ => logen ((Pm s ωa ωb m q.1).mul A) q.2 := by
    have h1 : MeasM2 fun q : (ℕ → ℝ) × ℝ => Pm s ωa ωb m q.1 :=
      ⟨(measM2_Pm m).1.comp measurable_fst, (measM2_Pm m).2.1.comp measurable_fst,
        (measM2_Pm m).2.2.1.comp measurable_fst, (measM2_Pm m).2.2.2.comp measurable_fst⟩
    exact measurable_logen_of (h1.mul (MeasM2.const A)) measurable_snd
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unif)).measurable

lemma abs_inner_le (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (h : ℕ → ℝ) :
    |∫ φ, logen ((Pm s ωa ωb m h).mul A) φ ∂unif| ≤ m * Real.log (KB s) + Real.log 2 + Real.log
        A.bnd := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ φ, |logen ((Pm s ωa ωb m h).mul A) φ| ∂unif
      ≤ ∫ _φ, (m * Real.log (KB s) + Real.log 2 + Real.log A.bnd) ∂unif :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun φ => abs_logen_Pm_mul_le hs hA m h
              φ)
    _ = _ := by simp

lemma Qf_zero {A : M2} : Qf k i s ωa ωb 0 A = ell A := by
  have : ∀ h : ℕ → ℝ, (Pm s ωa ωb 0 h).mul A = A := by
    intro h; simp only [Pm, M2.mul, M2.one]; cases A; simp
  simp only [Qf, this, integral_const, ell_eq]
  simp

end Recursion

section Step

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

/-- The integrand of the recursion step. -/
noncomputable def Lf (s ωa ωb : ℝ) (m : ℕ) (A : M2) (a : ℝ) (h' : ℕ → ℝ) (φ : ℝ) : ℝ :=
  logen ((Pm s ωa ωb m (tail h')).mul ((Bm s (ωb * h' 0)).mul ((rot a).mul A))) φ

lemma measurable_Lf (m : ℕ) (A : M2) :
    Measurable fun q : (ℝ × (ℕ → ℝ)) × ℝ => Lf s ωa ωb m A q.1.1 q.1.2 q.2 := by
  have hP : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => Pm s ωa ωb m (tail q.1.2) := by
    have hm : Measurable fun q : (ℝ × (ℕ → ℝ)) × ℝ => tail q.1.2 :=
      measurable_tail.comp (measurable_snd.comp measurable_fst)
    exact ⟨(measM2_Pm m).1.comp hm, (measM2_Pm m).2.1.comp hm, (measM2_Pm m).2.2.1.comp hm,
      (measM2_Pm m).2.2.2.comp hm⟩
  have hB : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => Bm s (ωb * q.1.2 0) :=
    measM2_Bm s (measurable_const.mul ((measurable_pi_apply 0).comp (measurable_snd.comp
        measurable_fst)))
  have hR : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => rot q.1.1 :=
    measM2_rot (measurable_fst.comp measurable_fst)
  exact measurable_logen_of (hP.mul (hB.mul (hR.mul (MeasM2.const A)))) measurable_snd

lemma abs_Lf_le (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (a : ℝ) (h' : ℕ → ℝ) (φ : ℝ) :
    |Lf s ωa ωb m A a h' φ| ≤ m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd) := by
  have hdet := det_Bm_rot_mul hs.ne' (ωb * h' 0) a hA
  refine (abs_logen_Pm_mul_le hs hdet m _ φ).trans ?_
  gcongr
  · exact bnd_pos hdet
  · exact bnd_Bm_rot_mul_le hs _ _ _

/-- Inner average over the angle. -/
noncomputable def Jf (s ωa ωb : ℝ) (m : ℕ) (A : M2) (a : ℝ) (h' : ℕ → ℝ) : ℝ :=
  ∫ φ, Lf s ωa ωb m A a h' φ ∂unif

lemma measurable_Jf (m : ℕ) (A : M2) :
    Measurable fun q : ℝ × (ℕ → ℝ) => Jf s ωa ωb m A q.1 q.2 :=
  ((measurable_Lf m A).stronglyMeasurable.integral_prod_right' (ν := unif)).measurable

lemma abs_Jf_le (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (a : ℝ) (h' : ℕ → ℝ) :
    |Jf s ωa ωb m A a h'| ≤ m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd) := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ φ, |Lf s ωa ωb m A a h' φ| ∂unif
      ≤ ∫ _φ, (m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd)) ∂unif :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun φ => abs_Lf_le hs m hA a h' φ)
    _ = _ := by simp

/-- Outer average over the remaining holding times. -/
noncomputable def Gq (s ωa ωb : ℝ) (m : ℕ) (A : M2) (a : ℝ) : ℝ :=
  ∫ h', Jf s ωa ωb m A a h' ∂refMeasure k (i + 1)

lemma measurable_Gq (m : ℕ) (A : M2) : Measurable fun a => Gq k i s ωa ωb m A a :=
  ((measurable_Jf m A).stronglyMeasurable.integral_prod_right' (ν := refMeasure k (i +
      1))).measurable

lemma abs_Gq_le (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (a : ℝ) :
    |Gq k i s ωa ωb m A a| ≤ m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd) := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ h', |Jf s ωa ωb m A a h'| ∂refMeasure k (i + 1)
      ≤ ∫ _h', (m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd)) ∂refMeasure k (i + 1) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun h' => abs_Jf_le hs m hA a h')
    _ = _ := by simp

lemma Gq_periodic (m : ℕ) (A : M2) : Function.Periodic (Gq k i s ωa ωb m A) (2 * Real.pi) := by
  intro a; simp only [Gq, Jf, Lf, rot_periodic a]

end Step

section StepLemmas

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

lemma Pm_succ_cons (m : ℕ) (x : ℝ) (h' : ℕ → ℝ) (A : M2) :
    (Pm s ωa ωb (m + 1) (cons x h')).mul A =
      (Pm s ωa ωb m (tail h')).mul ((Bm s (ωb * h' 0)).mul ((rot (ωa * x)).mul A)) := by
  change ((Pm s ωa ωb m (tail (tail (cons x h')))).mul (Mc s ωa ωb (cons x h' 0) (cons x h' 1))).mul
      A = _
  rw [tail_cons, cons_zero, show cons x h' 1 = h' 0 from rfl, Mc, M2.mul_assoc, M2.mul_assoc]

/-- First identity: the step as an integral over the first rotation angle. -/
lemma Qf_succ_eq (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) :
    Qf k i s ωa ωb (m + 1) A = ∫ x, Gq k i s ωa ωb m A (ωa * x) ∂expLaw (k i) := by
  unfold Qf
  rw [integral_refMeasure_split k i (measurable_inner (m + 1)) (abs_inner_le hs (m + 1) hA)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Gq, Jf, Lf, Pm_succ_cons]

/-- Splitting `refMeasure k (i + 1)` once more. -/
lemma integral_Jf_split (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (a : ℝ) :
    Gq k i s ωa ωb m A a = ∫ y, (∫ g, (∫ φ, logen ((Pm s ωa ωb m g).mul
      ((Bm s (ωb * y)).mul ((rot a).mul A))) φ ∂unif) ∂refMeasure k i) ∂expLaw (k (i + 1)) := by
  unfold Gq
  have hmJ : Measurable fun h' : ℕ → ℝ => Jf s ωa ωb m A a h' :=
    Measurable.of_uncurry_left (f := Jf s ωa ωb m A) (measurable_Jf m A)
  rw [integral_refMeasure_split k (i + 1) hmJ (abs_Jf_le hs m hA a), fin2_add_one_add_one]
  rfl

lemma Gq_ge (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (a : ℝ) {c : ℝ}
    (IH : ∀ A' : M2, A'.det = 1 → c ≤ Qf k i s ωa ωb m A') : c ≤ Gq k i s ωa ωb m A a := by
  rw [integral_Jf_split k i hs m hA a]
  have hpt : ∀ y, c ≤ ∫ g, (∫ φ, logen ((Pm s ωa ωb m g).mul
      ((Bm s (ωb * y)).mul ((rot a).mul A))) φ ∂unif) ∂refMeasure k i :=
    fun y => IH _ (det_Bm_rot_mul hs.ne' _ a hA)
  have hmeas : Measurable fun y : ℝ => ∫ g, (∫ φ, logen ((Pm s ωa ωb m g).mul
      ((Bm s (ωb * y)).mul ((rot a).mul A))) φ ∂unif) ∂refMeasure k i := by
    have h1 : Measurable fun q : (ℝ × (ℕ → ℝ)) × ℝ => logen ((Pm s ωa ωb m q.1.2).mul
        ((Bm s (ωb * q.1.1)).mul ((rot a).mul A))) q.2 := by
      have hP : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => Pm s ωa ωb m q.1.2 :=
        ⟨(measM2_Pm m).1.comp (measurable_snd.comp measurable_fst),
          (measM2_Pm m).2.1.comp (measurable_snd.comp measurable_fst),
          (measM2_Pm m).2.2.1.comp (measurable_snd.comp measurable_fst),
          (measM2_Pm m).2.2.2.comp (measurable_snd.comp measurable_fst)⟩
      have hB : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => Bm s (ωb * q.1.1) :=
        measM2_Bm s (measurable_const.mul (measurable_fst.comp measurable_fst))
      exact measurable_logen_of (hP.mul (hB.mul (MeasM2.const _))) measurable_snd
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := unif)).measurable
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := refMeasure k i)).measurable
  have hbd : ∀ y, |∫ g, (∫ φ, logen ((Pm s ωa ωb m g).mul
      ((Bm s (ωb * y)).mul ((rot a).mul A))) φ ∂unif) ∂refMeasure k i| ≤
      m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd) := by
    intro y
    refine (abs_integral_le_integral_abs).trans ?_
    have hdet := det_Bm_rot_mul hs.ne' (ωb * y) a hA
    calc ∫ g, |∫ φ, logen ((Pm s ωa ωb m g).mul ((Bm s (ωb * y)).mul ((rot a).mul A))) φ ∂unif|
          ∂refMeasure k i
        ≤ ∫ _g, (m * Real.log (KB s) + Real.log 2 + Real.log (KB s * A.bnd)) ∂refMeasure k i := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun g => ?_)
          refine (abs_inner_le hs m hdet g).trans ?_
          dsimp only
          gcongr
          · exact bnd_pos hdet
          · exact bnd_Bm_rot_mul_le hs _ _ _
      _ = _ := by simp
  calc c = ∫ _y, c ∂expLaw (k (i + 1)) := by simp
    _ ≤ _ := integral_mono (integrable_const c) (integrable_of_abs_le hmeas hbd) hpt

end StepLemmas

section Avg

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

lemma integrable_logen {A : M2} (hA : A.det = 1) : Integrable (logen A) unif :=
  integrable_of_abs_le (continuous_logen hA).measurable (abs_logen_le hA)

/-- Average over the rotation angle, for fixed remaining holding times. -/
lemma integral_Jf_unif (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) (h' : ℕ → ℝ) :
    ∫ a, Jf s ωa ωb m A a h' ∂unif =
      ell A + ∫ θ, logen ((Pm s ωa ωb m (tail h')).mul (Bm s (ωb * h' 0))) θ ∂unif := by
  set PB := (Pm s ωa ωb m (tail h')).mul (Bm s (ωb * h' 0)) with hPB
  have hPBdet : PB.det = 1 := by rw [hPB, M2.det_mul, det_Pm hs.ne', det_Bm hs.ne', one_mul]
  have hLm : Measurable fun q : ℝ × ℝ => Lf s ωa ωb m A q.1 h' q.2 := by
    unfold Lf
    exact measurable_logen_of ((MeasM2.const _).mul ((MeasM2.const _).mul
      ((measM2_rot measurable_fst).mul (MeasM2.const A)))) measurable_snd
  have hLint : Integrable (fun q : ℝ × ℝ => Lf s ωa ωb m A q.1 h' q.2) (unif.prod unif) :=
    integrable_of_abs_le hLm (fun q => abs_Lf_le hs m hA q.1 h' q.2)
  unfold Jf
  rw [integral_integral_swap hLint]
  have hpt : ∀ φ, ∫ a, Lf s ωa ωb m A a h' φ ∂unif = logen A φ + ∫ θ, logen PB θ ∂unif := by
    intro φ
    obtain ⟨ψ, hψ⟩ := logen_mul_rot hA hPBdet φ
    have : ∀ a, Lf s ωa ωb m A a h' φ = logen A φ + logen PB (ψ + a) := by
      intro a
      rw [← hψ a, hPB, M2.mul_assoc]
      rfl
    simp_rw [this]
    rw [integral_add (integrable_const _) (by
      have := integrable_logen hPBdet
      exact integrable_of_abs_le ((continuous_logen hPBdet).comp (continuous_const.add
          continuous_id)).measurable
        (fun a => abs_logen_le hPBdet _)), integral_const,
      integral_unif_shift' (continuous_logen hPBdet) (periodic_logen PB)]
    simp
  simp_rw [hpt]
  rw [integral_add (integrable_logen hA) (integrable_const _), integral_const, ← ell_eq]
  simp

lemma avg_Gq (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) :
    ∫ a, Gq k i s ωa ωb m A a ∂unif =
      ell A + ∫ y, Qf k i s ωa ωb m (Bm s (ωb * y)) ∂expLaw (k (i + 1)) := by
  have hJint : Integrable (fun q : ℝ × (ℕ → ℝ) => Jf s ωa ωb m A q.1 q.2) (unif.prod (refMeasure k
      (i + 1))) :=
    integrable_of_abs_le (measurable_Jf m A) (fun q => abs_Jf_le hs m hA q.1 q.2)
  unfold Gq
  rw [integral_integral_swap hJint]
  simp_rw [integral_Jf_unif hs m hA]
  set K : (ℕ → ℝ) → ℝ := fun h' => ∫ θ, logen ((Pm s ωa ωb m (tail h')).mul (Bm s (ωb * h' 0))) θ
      ∂unif
    with hK
  have hKm : Measurable K := by
    have h1 : Measurable fun q : (ℕ → ℝ) × ℝ =>
        logen ((Pm s ωa ωb m (tail q.1)).mul (Bm s (ωb * q.1 0))) q.2 := by
      have hm : Measurable fun q : (ℕ → ℝ) × ℝ => tail q.1 := measurable_tail.comp measurable_fst
      have hP : MeasM2 fun q : (ℕ → ℝ) × ℝ => Pm s ωa ωb m (tail q.1) :=
        ⟨(measM2_Pm m).1.comp hm, (measM2_Pm m).2.1.comp hm, (measM2_Pm m).2.2.1.comp hm,
          (measM2_Pm m).2.2.2.comp hm⟩
      exact measurable_logen_of (hP.mul (measM2_Bm s (measurable_const.mul
        ((measurable_pi_apply 0).comp measurable_fst)))) measurable_snd
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := unif)).measurable
  have hKb : ∀ h', |K h'| ≤ m * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s) := by
    intro h'
    have hdet := det_Bm hs.ne' (ωb * h' 0)
    refine (abs_inner_le hs m hdet (tail h')).trans ?_
    gcongr
    · exact bnd_pos hdet
    · exact bnd_Bm_le hs _
  rw [integral_add (integrable_const _) (integrable_of_abs_le hKm hKb), integral_const]
  have h1 : (refMeasure k (i + 1)).real univ = 1 := by simp [measureReal_def]
  rw [h1, one_smul]
  congr 1
  rw [integral_refMeasure_split k (i + 1) hKm hKb, fin2_add_one_add_one]
  rfl

end Avg

section Main

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

lemma measurable_Qf_Bm (m : ℕ) :
    Measurable fun y : ℝ => Qf k i s ωa ωb m (Bm s (ωb * y)) := by
  have h1 : Measurable fun q : (ℝ × (ℕ → ℝ)) × ℝ =>
      logen ((Pm s ωa ωb m q.1.2).mul (Bm s (ωb * q.1.1))) q.2 := by
    have hP : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => Pm s ωa ωb m q.1.2 :=
      ⟨(measM2_Pm m).1.comp (measurable_snd.comp measurable_fst),
        (measM2_Pm m).2.1.comp (measurable_snd.comp measurable_fst),
        (measM2_Pm m).2.2.1.comp (measurable_snd.comp measurable_fst),
        (measM2_Pm m).2.2.2.comp (measurable_snd.comp measurable_fst)⟩
    have hB : MeasM2 fun q : (ℝ × (ℕ → ℝ)) × ℝ => Bm s (ωb * q.1.1) :=
      measM2_Bm s (measurable_const.mul (measurable_fst.comp measurable_fst))
    exact measurable_logen_of (hP.mul hB) measurable_snd
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := unif)).measurable
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := refMeasure k i)).measurable

lemma abs_Qf_le (hs : 0 < s) (m : ℕ) {A : M2} (hA : A.det = 1) :
    |Qf k i s ωa ωb m A| ≤ m * Real.log (KB s) + Real.log 2 + Real.log A.bnd := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ h, |∫ φ, logen ((Pm s ωa ωb m h).mul A) φ ∂unif| ∂refMeasure k i
      ≤ ∫ _h, (m * Real.log (KB s) + Real.log 2 + Real.log A.bnd) ∂refMeasure k i :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun h => abs_inner_le hs m hA h)
    _ = _ := by simp

/-- **The growth recursion.** -/
theorem Qf_ge (hk : ∀ j, 0 < k j) (hs : 0 < s) (hωa : 0 < ωa) :
    ∀ m (A : M2), A.det = 1 →
      pS (k i) ωa ^ 2 * (∫ y, ell (Bm s (ωb * y)) ∂expLaw (k (i + 1))) * m + pS (k i) ωa * ell A ≤
        Qf k i s ωa ωb m A := by
  set p := pS (k i) ωa with hp
  set cE := ∫ y, ell (Bm s (ωb * y)) ∂expLaw (k (i + 1)) with hcE
  have hp0 := pS_pos (hk i) hωa
  have hp1 := pS_le_one (hk i) hωa
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [Qf_zero]
    have := ell_nonneg hA
    simp only [CharP.cast_eq_zero, mul_zero, zero_add]
    nlinarith
  | succ m ih =>
    intro A hA
    rw [Qf_succ_eq k i hs m hA]
    set γ := p ^ 2 * cE
    have hlow : ∀ a, γ * m ≤ Gq k i s ωa ωb m A a := fun a =>
      Gq_ge k i hs m hA a (fun A' hA' => by
        have := ih A' hA'; have := ell_nonneg hA'; nlinarith)
    have hup : ∀ a, Gq k i s ωa ωb m A a ≤ m * Real.log (KB s) + Real.log 2 + Real.log (KB s *
        A.bnd) :=
      fun a => (le_abs_self _).trans (abs_Gq_le k i hs m hA a)
    have hsp := spread' (hk i) hωa (measurable_Gq k i m A) (Gq_periodic k i m A) hlow hup
    rw [avg_Gq k i hs m hA] at hsp
    -- lower bound for the averaged term
    have hQB : γ * m + p * cE ≤ ∫ y, Qf k i s ωa ωb m (Bm s (ωb * y)) ∂expLaw (k (i + 1)) := by
      have hcont := continuous_ell_Bm hs.ne'
      have hellint : Integrable (fun y => ell (Bm s (ωb * y))) (expLaw (k (i + 1))) :=
        integrable_of_abs_le (hcont.comp (continuous_const.mul continuous_id)).measurable
          (fun y => by
            rw [abs_of_nonneg (ell_nonneg (det_Bm hs.ne' _))]; exact ell_Bm_le hs _)
      have hQint : Integrable (fun y => Qf k i s ωa ωb m (Bm s (ωb * y))) (expLaw (k (i + 1))) :=
        integrable_of_abs_le (C := m * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s))
          (measurable_Qf_Bm k i m)
          (fun y => (abs_Qf_le k i hs m (det_Bm hs.ne' _)).trans (by
            gcongr
            · exact bnd_pos (det_Bm hs.ne' _)
            · exact bnd_Bm_le hs _))
      calc γ * m + p * cE = ∫ y, (γ * m + p * ell (Bm s (ωb * y))) ∂expLaw (k (i + 1)) := by
            rw [integral_add (integrable_const _) (hellint.const_mul p), integral_const,
              integral_const_mul]
            simp [hcE]
        _ ≤ _ := integral_mono ((integrable_const _).add (hellint.const_mul p)) hQint
            (fun y => ih _ (det_Bm hs.ne' _))
    have hell := ell_nonneg hA
    push_cast
    nlinarith [hsp, hQB, mul_le_mul_of_nonneg_left hQB hp0.le]

end Main

section VRec

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

/-- Expected log-growth from a fixed unit vector. -/
noncomputable def Vf (s ωa ωb : ℝ) (n : ℕ) (w : ℝ × ℝ) : ℝ :=
  ∫ h, Real.log (en ((Pm s ωa ωb n h).act w)) ∂refMeasure k i

lemma log_en_Pm_act (n : ℕ) (h : ℕ → ℝ) (ψ : ℝ) :
    Real.log (en ((Pm s ωa ωb n h).act (uvec ψ))) = logen ((Pm s ωa ωb n h).mul M2.one) ψ := by
  unfold logen; rw [M2.act_mul, M2.act_one]

lemma measurable_log_en_Pm (n : ℕ) (ψ : ℝ) :
    Measurable fun h : ℕ → ℝ => Real.log (en ((Pm s ωa ωb n h).act (uvec ψ))) := by
  simp_rw [log_en_Pm_act]
  exact measurable_logen_of ((measM2_Pm n).mul (MeasM2.const _)) measurable_const

lemma abs_log_en_Pm_le (hs : 0 < s) (n : ℕ) (h : ℕ → ℝ) (ψ : ℝ) :
    |Real.log (en ((Pm s ωa ωb n h).act (uvec ψ)))| ≤ n * Real.log (KB s) + Real.log 2 + Real.log
        2 := by
  rw [log_en_Pm_act]
  have hone : M2.one.det = 1 := by simp [M2.one, M2.det]
  have := abs_logen_Pm_mul_le (ωa := ωa) (ωb := ωb) hs hone n h ψ
  simpa [M2.bnd, M2.one, one_add_one_eq_two] using this

lemma Vf_succ_eq (hs : 0 < s) (n : ℕ) (ψ : ℝ) :
    Vf k i s ωa ωb (n + 1) (uvec ψ) = ∫ x, (∫ h', logen ((Pm s ωa ωb n (tail h')).mul
      (Bm s (ωb * h' 0))) (ψ + ωa * x) ∂refMeasure k (i + 1)) ∂expLaw (k i) := by
  unfold Vf
  rw [integral_refMeasure_split k i (measurable_log_en_Pm (n + 1) ψ) (abs_log_en_Pm_le hs (n + 1) ·
      ψ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun h' => ?_)
  have := Pm_succ_cons (s := s) (ωa := ωa) (ωb := ωb) n x h' M2.one
  simp only
  rw [log_en_Pm_act, this]
  unfold logen
  rw [M2.act_mul, M2.act_mul, M2.act_mul, M2.act_one, rot_act_uvec, M2.act_mul]

end VRec

section VMain

variable {s ωa ωb : ℝ} (k : Fin 2 → ℝ) (i : Fin 2)

lemma measurable_logen_PmB (n : ℕ) {β : Type*} [MeasurableSpace β] {G : β → ℕ → ℝ} {Y Φ : β → ℝ}
    (hG : Measurable G) (hY : Measurable Y) (hΦ : Measurable Φ) :
    Measurable fun q => logen ((Pm s ωa ωb n (G q)).mul (Bm s (ωb * Y q))) (Φ q) := by
  have hP : MeasM2 fun q => Pm s ωa ωb n (G q) :=
    ⟨(measM2_Pm n).1.comp hG, (measM2_Pm n).2.1.comp hG, (measM2_Pm n).2.2.1.comp hG,
      (measM2_Pm n).2.2.2.comp hG⟩
  exact measurable_logen_of (hP.mul (measM2_Bm s (measurable_const.mul hY))) hΦ

lemma abs_logen_PmB_le (hs : 0 < s) (n : ℕ) (g : ℕ → ℝ) (y φ : ℝ) :
    |logen ((Pm s ωa ωb n g).mul (Bm s (ωb * y))) φ| ≤
      n * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s) := by
  have hdet := det_Bm hs.ne' (ωb * y)
  refine (abs_logen_Pm_mul_le hs hdet n g φ).trans ?_
  gcongr
  · exact bnd_pos hdet
  · exact bnd_Bm_le hs _

/-- The averaged quantity after one `B`. -/
lemma integral_K_eq (hs : 0 < s) (n : ℕ) :
    ∫ h', (∫ θ, logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) θ ∂unif) ∂refMeasure k (i +
        1) =
      ∫ y, Qf k i s ωa ωb n (Bm s (ωb * y)) ∂expLaw (k (i + 1)) := by
  have hKm : Measurable fun h' : ℕ → ℝ =>
      ∫ θ, logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) θ ∂unif :=
    ((measurable_logen_PmB n (measurable_tail.comp measurable_fst)
      ((measurable_pi_apply 0).comp measurable_fst)
          measurable_snd).stronglyMeasurable.integral_prod_right'
        (ν := unif)).measurable
  have hKb : ∀ h' : ℕ → ℝ, |∫ θ, logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) θ ∂unif| ≤
      n * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s) := by
    intro h'
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ θ, |logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) θ| ∂unif
        ≤ ∫ _θ, (n * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s)) ∂unif :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun θ => abs_logen_PmB_le hs n _ _ θ)
      _ = _ := by simp
  rw [integral_refMeasure_split k (i + 1) hKm hKb, fin2_add_one_add_one]
  rfl

/-- The integrand of the `V` step as a function of the first angle. -/
noncomputable def gVf (s ωa ωb : ℝ) (n : ℕ) (ψ a : ℝ) : ℝ :=
  ∫ h', logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) (ψ + a) ∂refMeasure k (i + 1)

lemma measurable_gVf (n : ℕ) (ψ : ℝ) : Measurable (gVf k i s ωa ωb n ψ) := by
  have hint2 : Measurable fun q : ℝ × (ℕ → ℝ) =>
      logen ((Pm s ωa ωb n (tail q.2)).mul (Bm s (ωb * q.2 0))) (ψ + q.1) :=
    measurable_logen_PmB n (measurable_tail.comp measurable_snd)
      ((measurable_pi_apply 0).comp measurable_snd) (measurable_const.add measurable_fst)
  exact (hint2.stronglyMeasurable.integral_prod_right' (ν := refMeasure k (i + 1))).measurable

lemma abs_gVf_le (hs : 0 < s) (n : ℕ) (ψ a : ℝ) :
    |gVf k i s ωa ωb n ψ a| ≤ n * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s) := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ h', |logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) (ψ + a)| ∂refMeasure k (i + 1)
      ≤ ∫ _h', (n * Real.log (KB s) + Real.log 2 + Real.log (2 + 1 / s + s)) ∂refMeasure k (i +
          1) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun h' => abs_logen_PmB_le hs n _ _ _)
    _ = _ := by simp

lemma gVf_periodic (n : ℕ) (ψ : ℝ) : Function.Periodic (gVf k i s ωa ωb n ψ) (2 * Real.pi) := by
  intro a
  simp only [gVf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h' => ?_)
  simp only
  rw [← add_assoc, periodic_logen]

lemma Vf_succ_eq' (hs : 0 < s) (n : ℕ) (ψ : ℝ) :
    Vf k i s ωa ωb (n + 1) (uvec ψ) = ∫ x, gVf k i s ωa ωb n ψ (ωa * x) ∂expLaw (k i) := by
  unfold gVf; exact Vf_succ_eq k i hs n ψ

/-- **Growth from a fixed direction.** -/
theorem Vf_ge (hk : ∀ j, 0 < k j) (hs : 0 < s) (hωa : 0 < ωa) :
    ∀ n ψ, pS (k i) ωa ^ 2 * (∫ y, ell (Bm s (ωb * y)) ∂expLaw (k (i + 1))) * n -
      (pS (k i) ωa ^ 2 * (∫ y, ell (Bm s (ωb * y)) ∂expLaw (k (i + 1))) + Real.log (2 + 1 / s + s))
          /
        pS (k i) ωa ≤ Vf k i s ωa ωb n (uvec ψ) := by
  set p := pS (k i) ωa with hp
  set cE := ∫ y, ell (Bm s (ωb * y)) ∂expLaw (k (i + 1)) with hcE
  set γ := p ^ 2 * cE with hγ
  set cB := Real.log (2 + 1 / s + s) with hcB
  have hp0 := pS_pos (hk i) hωa
  have hp1 := pS_le_one (hk i) hωa
  have hcB0 : 0 ≤ cB := Real.log_nonneg (by have h : 0 < 1 / s := (by positivity); linarith)
  have hcE0 : 0 ≤ cE := integral_nonneg fun y => ell_nonneg (det_Bm hs.ne' _)
  have hγ0 : 0 ≤ γ := by positivity
  set C0 := (γ + cB) / p with hC0
  have hQ := Qf_ge (ωb := ωb) k i hk hs hωa
  intro n
  induction n with
  | zero =>
    intro ψ
    have : Vf k i s ωa ωb 0 (uvec ψ) = 0 := by simp [Vf, Pm, en_uvec]
    rw [this]
    have : 0 ≤ C0 := by positivity
    simp only [CharP.cast_eq_zero, mul_zero, zero_sub]
    linarith
  | succ n ih =>
    intro ψ
    rw [Vf_succ_eq' k i hs n ψ]
    -- the lower bound on `gV`
    have hlow : ∀ a, γ * n - C0 - cB ≤ gVf k i s ωa ωb n ψ a := by
      intro a
      have hsplit : gVf k i s ωa ωb n ψ a = ∫ y, (∫ g, logen ((Pm s ωa ωb n g).mul
          (Bm s (ωb * y))) (ψ + a) ∂refMeasure k i) ∂expLaw (k (i + 1)) := by
        unfold gVf
        rw [integral_refMeasure_split k (i + 1)
          (measurable_logen_PmB n measurable_tail (measurable_pi_apply 0) measurable_const)
          (fun h' => abs_logen_PmB_le hs n _ _ _), fin2_add_one_add_one]
        rfl
      rw [hsplit]
      have hpt : ∀ y, γ * n - C0 - cB ≤ ∫ g, logen ((Pm s ωa ωb n g).mul (Bm s (ωb * y))) (ψ + a)
          ∂refMeasure k i := by
        intro y
        have hB := det_Bm hs.ne' (ωb * y)
        have hz := en_act_ne_zero hB (uvec_ne_zero (ψ + a))
        obtain ⟨ψ', hψ'⟩ := exists_polar hz
        have hpos := en_pos hz
        have heq : ∀ g, logen ((Pm s ωa ωb n g).mul (Bm s (ωb * y))) (ψ + a) =
            Real.log (en ((Bm s (ωb * y)).act (uvec (ψ + a)))) +
              Real.log (en ((Pm s ωa ωb n g).act (uvec ψ'))) := by
          intro g
          unfold logen
          rw [M2.act_mul]
          conv_lhs => rw [hψ']
          rw [M2.act_smul, en_smul, abs_of_pos hpos,
            Real.log_mul hpos.ne' (en_pos (en_act_ne_zero (det_Pm hs.ne' n g) (uvec_ne_zero
                ψ'))).ne']
        simp_rw [heq]
        rw [integral_add (integrable_const _) (integrable_of_abs_le (measurable_log_en_Pm n ψ')
          (fun g => abs_log_en_Pm_le hs n g ψ')), integral_const]
        have h1 : -cB ≤ Real.log (en ((Bm s (ωb * y)).act (uvec (ψ + a)))) := by
          have := logen_ge hB (ψ + a)
          have h2 : Real.log (Bm s (ωb * y)).bnd ≤ cB :=
            Real.log_le_log (bnd_pos hB) (bnd_Bm_le hs _)
          unfold logen at this
          linarith
        have h3 := ih ψ'
        simp only [probReal_univ, smul_eq_mul, one_mul]
        unfold Vf at h3
        linarith
      have hmeas : Measurable fun y : ℝ => ∫ g, logen ((Pm s ωa ωb n g).mul (Bm s (ωb * y))) (ψ + a)
          ∂refMeasure k i :=
        ((measurable_logen_PmB n measurable_snd measurable_fst
            measurable_const).stronglyMeasurable.integral_prod_right'
          (ν := refMeasure k i)).measurable
      have hbd : ∀ y, |∫ g, logen ((Pm s ωa ωb n g).mul (Bm s (ωb * y))) (ψ + a) ∂refMeasure k i| ≤
          n * Real.log (KB s) + Real.log 2 + cB := by
        intro y
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ g, |logen ((Pm s ωa ωb n g).mul (Bm s (ωb * y))) (ψ + a)| ∂refMeasure k i
            ≤ ∫ _g, (n * Real.log (KB s) + Real.log 2 + cB) ∂refMeasure k i :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun g => abs_logen_PmB_le hs n _ _
                    _)
          _ = _ := by simp
      calc γ * n - C0 - cB = ∫ _y, (γ * n - C0 - cB) ∂expLaw (k (i + 1)) := by simp
        _ ≤ _ := integral_mono (integrable_const _) (integrable_of_abs_le hmeas hbd) hpt
    have hsp := spread' (hk i) hωa (measurable_gVf k i n ψ) (gVf_periodic k i n ψ) hlow
      (fun a => (le_abs_self _).trans (abs_gVf_le k i hs n ψ a))
    -- the average of `gV`
    have havg : γ * n ≤ ∫ a, gVf k i s ωa ωb n ψ a ∂unif := by
      have hjm : Measurable fun q : ℝ × (ℕ → ℝ) =>
          logen ((Pm s ωa ωb n (tail q.2)).mul (Bm s (ωb * q.2 0))) (ψ + q.1) :=
        measurable_logen_PmB n (measurable_tail.comp measurable_snd)
          ((measurable_pi_apply 0).comp measurable_snd) (measurable_const.add measurable_fst)
      have hjint : Integrable (fun q : ℝ × (ℕ → ℝ) =>
          logen ((Pm s ωa ωb n (tail q.2)).mul (Bm s (ωb * q.2 0))) (ψ + q.1))
          (unif.prod (refMeasure k (i + 1))) :=
        integrable_of_abs_le hjm (fun q => abs_logen_PmB_le hs n _ _ _)
      unfold gVf
      rw [integral_integral_swap hjint]
      have hshift : ∀ h' : ℕ → ℝ, ∫ a, logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) (ψ +
          a) ∂unif
          = ∫ θ, logen ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))) θ ∂unif := by
        intro h'
        have hdet : ((Pm s ωa ωb n (tail h')).mul (Bm s (ωb * h' 0))).det = 1 := by
          rw [M2.det_mul, det_Pm hs.ne', det_Bm hs.ne', one_mul]
        exact integral_unif_shift' (continuous_logen hdet) (periodic_logen _) ψ
      simp_rw [hshift]
      rw [integral_K_eq k i hs n]
      have hQint : Integrable (fun y => Qf k i s ωa ωb n (Bm s (ωb * y))) (expLaw (k (i + 1))) :=
        integrable_of_abs_le (C := n * Real.log (KB s) + Real.log 2 + cB)
          (measurable_Qf_Bm k i n)
          (fun y => (abs_Qf_le k i hs n (det_Bm hs.ne' _)).trans (by
            have := Real.log_le_log (bnd_pos (det_Bm hs.ne' (ωb * y))) (bnd_Bm_le hs (ωb * y))
            linarith))
      calc γ * n = ∫ _y, γ * n ∂expLaw (k (i + 1)) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hQint (fun y => by
            have := hQ n _ (det_Bm hs.ne' (ωb * y))
            have := ell_nonneg (det_Bm hs.ne' (ωb * y))
            have : 0 ≤ pS (k i) ωa * ell (Bm s (ωb * y)) := mul_nonneg hp0.le this
            linarith)
    rw [← hp] at hsp hp0 hp1
    have hpC0 : p * C0 = γ + cB := by rw [hC0]; field_simp
    push_cast
    nlinarith [hsp, havg, mul_le_mul_of_nonneg_left havg hp0.le, mul_nonneg hp0.le hcB0]

end VMain

/-- **Linear contraction**: a negative moment of the `N`-cycle growth is uniformly below one. -/
theorem lin_contract {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) {s ωa ωb : ℝ} (hs : 0 < s)
    (hs1 : s ≠ 1) (hωa : 0 < ωa) (hωb : 0 < ωb) :
    ∃ N : ℕ, ∃ θ ρ : ℝ, 0 < θ ∧ ρ < 1 ∧ ∀ ψ,
      ∫ h, Real.exp (-θ * Real.log (en ((Pm s ωa ωb N h).act (uvec ψ)))) ∂refMeasure k i ≤ ρ := by
  set p := pS (k i) ωa with hp
  set cE := ∫ y, ell (Bm s (ωb * y)) ∂expLaw (k (i + 1)) with hcE
  have hp0 := pS_pos (hk i) hωa
  have hcE0 : 0 < cE := cEll_pos hs hs1 (hk (i + 1)) hωb
  set γ := p ^ 2 * cE
  have hγ : 0 < γ := by positivity
  set C0 := (γ + Real.log (2 + 1 / s + s)) / p
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + C0) / γ)
  have hV : ∀ ψ, 1 ≤ Vf k i s ωa ωb N (uvec ψ) := by
    intro ψ
    have := Vf_ge (ωb := ωb) k i hk hs hωa N ψ
    have h2 : 1 + C0 < γ * N := by rw [div_lt_iff₀ hγ] at hN; linarith
    linarith
  set B := N * Real.log (KB s) + Real.log 2 + Real.log 2 with hB
  have hB0 : 0 ≤ B := by
    have := abs_log_en_Pm_le (ωa := ωa) (ωb := ωb) hs N (fun _ => 0) 0
    linarith [abs_nonneg (Real.log (en ((Pm s ωa ωb N (fun _ => 0)).act (uvec 0))))]
  set θ := min (1 / (B + 1)) (1 / (2 * (B + 1) ^ 2)) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : θ * B ≤ 1 := by
    have : θ ≤ 1 / (B + 1) := min_le_left _ _
    calc θ * B ≤ 1 / (B + 1) * B := by gcongr
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  have hθ2 : θ * B ^ 2 ≤ 1 / 2 := by
    have : θ ≤ 1 / (2 * (B + 1) ^ 2) := min_le_right _ _
    calc θ * B ^ 2 ≤ 1 / (2 * (B + 1) ^ 2) * B ^ 2 := by gcongr
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  refine ⟨N, θ, 1 - θ / 2, hθ0, by linarith, fun ψ => ?_⟩
  set X := fun h : ℕ → ℝ => Real.log (en ((Pm s ωa ωb N h).act (uvec ψ))) with hX
  have hXb : ∀ h, |X h| ≤ B := fun h => abs_log_en_Pm_le hs N h ψ
  have hXm : Measurable X := measurable_log_en_Pm N ψ
  have hpt : ∀ h, Real.exp (-θ * X h) ≤ 1 - θ * X h + θ ^ 2 * B ^ 2 := by
    intro h
    have hx : |-θ * X h| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hθ0]
      calc θ * |X h| ≤ θ * B := by gcongr; exact hXb h
        _ ≤ 1 := hθ1
    have := Real.abs_exp_sub_one_sub_id_le hx
    have h2 : (-θ * X h) ^ 2 ≤ θ ^ 2 * B ^ 2 := by
      rw [mul_pow, neg_sq, ← mul_pow]
      have : |θ * X h| ≤ θ * B := by rw [abs_mul, abs_of_pos hθ0]; gcongr; exact hXb h
      calc (θ * X h) ^ 2 = |θ * X h| ^ 2 := (sq_abs _).symm
        _ ≤ (θ * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = θ ^ 2 * B ^ 2 := by ring
    have h3 := (abs_le.1 this).2
    linarith
  have hXint : Integrable X (refMeasure k i) := integrable_of_abs_le hXm hXb
  have hEint : Integrable (fun h => Real.exp (-θ * X h)) (refMeasure k i) :=
    integrable_of_abs_le (C := Real.exp (θ * B)) ((measurable_const.mul hXm).exp) (fun h => by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have := (abs_le.1 (hXb h)).1
      nlinarith)
  calc ∫ h, Real.exp (-θ * X h) ∂refMeasure k i
      ≤ ∫ h, (1 - θ * X h + θ ^ 2 * B ^ 2) ∂refMeasure k i :=
        integral_mono hEint ((((integrable_const 1).sub (hXint.const_mul θ))).add (integrable_const
            _)) hpt
    _ = 1 - θ * Vf k i s ωa ωb N (uvec ψ) + θ ^ 2 * B ^ 2 := by
        have e1 : ∫ h, (1 - θ * X h + θ ^ 2 * B ^ 2) ∂refMeasure k i =
            ∫ h, ((1 + θ ^ 2 * B ^ 2) - θ * X h) ∂refMeasure k i :=
          integral_congr_ae (Filter.Eventually.of_forall fun h => by ring)
        rw [e1, integral_sub (integrable_const _) (hXint.const_mul θ), integral_const,
            integral_const_mul]
        simp only [probReal_univ, smul_eq_mul, one_mul, Vf, X]
        ring
    _ ≤ 1 - θ / 2 := by
        have := hV ψ
        nlinarith

end P1Q

section NL1

open MeasureTheory Filter Set Metric
open scoped NNReal Topology
/-! # Nonlinear flows near the equilibrium versus their linearisation -/

lemma phi_le_sq {s : ℝ} (hs : |s| ≤ 1) : phi s ≤ s ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hs
  unfold phi; linarith [(abs_le.1 this).2]

lemma sq_div_three_le_phi {s : ℝ} (hs : |s| ≤ 1 / 2) : s ^ 2 / 3 ≤ phi s := by
  have h1 : |s| ≤ 1 := by linarith
  have := Real.exp_bound h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, pow_zero,
    pow_one, Nat.succ_eq_add_one, zero_add, Nat.cast_ofNat, Nat.mul_one, Nat.cast_mul] at this
  have h3 := (abs_le.1 this).1
  have hcube : |s| ^ 3 ≤ |s| ^ 2 / 2 := by
    have : |s| ^ 3 = |s| ^ 2 * |s| := by ring
    rw [this]; nlinarith [sq_nonneg |s|, abs_nonneg s]
  have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
  unfold phi
  norm_num at h3
  nlinarith

lemma phi_mono_pos {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : phi t ≤ phi s := by
  unfold phi
  have h1 : Real.exp s = Real.exp t * Real.exp (s - t) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (s - t)
  have h3 : 1 ≤ Real.exp t := Real.one_le_exp ht
  nlinarith

lemma phi_mono_neg {s t : ℝ} (ht : t ≤ 0) (hst : s ≤ t) : phi t ≤ phi s := by
  unfold phi
  have h1 : Real.exp s = Real.exp t * Real.exp (-(t - s)) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(t - s))
  have h3 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
  have h4 := Real.exp_pos t
  nlinarith

/-- The far-field lower bound of `φ`. -/
noncomputable def phi0 : ℝ := min (phi (1 / 2)) (phi (-1 / 2))

lemma phi0_pos : 0 < phi0 := by
  unfold phi0
  apply lt_min
  · have := sq_div_three_le_phi (s := 1 / 2) (by norm_num [abs_of_pos]); nlinarith
  · have := sq_div_three_le_phi (s := -1 / 2) (by norm_num [abs_of_neg]); nlinarith

lemma phi0_le_phi {s : ℝ} (hs : 1 / 2 ≤ |s|) : phi0 ≤ phi s := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    exact (min_le_left _ _).trans (phi_mono_pos (by norm_num) hs)
  · rw [abs_of_nonpos h] at hs
    exact (min_le_right _ _).trans (phi_mono_neg (by norm_num) (by linarith))

section Energy

variable {α β : ℝ}

lemma norm_prod_eq (w : ℝ × ℝ) : ‖w‖ = max |w.1| |w.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

lemma lvG_le (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) :
    lvG α β w ≤ (α + β) * ‖w‖ ^ 2 := by
  rw [norm_prod_eq] at hw ⊢
  have hu : |w.1| ≤ 1 := (le_max_left _ _).trans hw
  have hv : |w.2| ≤ 1 := (le_max_right _ _).trans hw
  have h1 := phi_le_sq hu
  have h2 := phi_le_sq hv
  have h3 : w.1 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h4 : w.2 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  unfold lvG
  nlinarith

lemma lvG_ge (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1 / 2) :
    min α β * ‖w‖ ^ 2 / 3 ≤ lvG α β w := by
  rw [norm_prod_eq] at hw ⊢
  have hu : |w.1| ≤ 1 / 2 := (le_max_left _ _).trans hw
  have hv : |w.2| ≤ 1 / 2 := (le_max_right _ _).trans hw
  have h1 := sq_div_three_le_phi hu
  have h2 := sq_div_three_le_phi hv
  have hm : (max |w.1| |w.2|) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
    rcases le_total |w.1| |w.2| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg w.1]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg w.2]
  have hma := min_le_left α β
  have hmb := min_le_right α β
  have hmpos : 0 < min α β := lt_min hα hβ
  unfold lvG
  nlinarith [sq_nonneg w.1, sq_nonneg w.2]

lemma lvG_ge_far (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : 1 / 2 ≤ ‖w‖) :
    min α β * phi0 ≤ lvG α β w := by
  rw [norm_prod_eq] at hw
  have hp1 := phi_nonneg w.1
  have hp2 := phi_nonneg w.2
  have h0 := phi0_pos
  unfold lvG
  rcases le_total |w.1| |w.2| with h | h
  · rw [max_eq_right h] at hw
    have := phi0_le_phi hw
    have := min_le_left α β
    nlinarith
  · rw [max_eq_left h] at hw
    have := phi0_le_phi hw
    have := min_le_right α β
    nlinarith

lemma norm_lt_half_of_lvG (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ}
    (hw : lvG α β w < min α β * phi0) : ‖w‖ < 1 / 2 := by
  by_contra h
  exact absurd (lvG_ge_far hα hβ (not_lt.1 h)) (not_le.2 hw)

/-- Radius below which the flow stays in the half-ball. -/
noncomputable def r0 (α β : ℝ) : ℝ := min (1 / 2) (Real.sqrt (min α β * phi0 / (2 * (α + β))))

lemma r0_pos (hα : 0 < α) (hβ : 0 < β) : 0 < r0 α β := by
  unfold r0
  apply lt_min (by norm_num)
  apply Real.sqrt_pos.2
  have := lt_min hα hβ
  have := phi0_pos
  positivity

lemma lvG_lt_of_norm_le (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : ‖w‖ ≤ r0 α β) :
    lvG α β w < min α β * phi0 := by
  have hw1 : ‖w‖ ≤ 1 := hw.trans ((min_le_left _ _).trans (by norm_num))
  have h1 := lvG_le hα hβ hw1
  have hm : 0 < min α β * phi0 := mul_pos (lt_min hα hβ) phi0_pos
  have hsq : ‖w‖ ^ 2 ≤ min α β * phi0 / (2 * (α + β)) := by
    have := hw.trans (min_le_right _ _)
    calc ‖w‖ ^ 2 ≤ (Real.sqrt (min α β * phi0 / (2 * (α + β)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := Real.sq_sqrt (by positivity)
  have hab : 0 < α + β := by linarith
  calc lvG α β w ≤ (α + β) * ‖w‖ ^ 2 := h1
    _ ≤ (α + β) * (min α β * phi0 / (2 * (α + β))) := by gcongr
    _ = min α β * phi0 / 2 := by field_simp
    _ < min α β * phi0 := by linarith

/-- Constant comparing the flow with its initial point. -/
noncomputable def ccst (α β : ℝ) : ℝ := Real.sqrt (3 * (α + β) / min α β)

lemma flow_bound (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : ‖w‖ ≤ r0 α β) {t : ℝ} (ht : 0 ≤ t) :
    ‖gflow (goodField_lv hα hβ) t w‖ < 1 / 2 ∧
      ‖gflow (goodField_lv hα hβ) t w‖ ≤ ccst α β * ‖w‖ := by
  have hG := gflow_G (goodField_lv hα hβ) w ht
  have hlt := lvG_lt_of_norm_le hα hβ hw
  have h1 : ‖gflow (goodField_lv hα hβ) t w‖ < 1 / 2 := norm_lt_half_of_lvG hα hβ (hG ▸ hlt)
  refine ⟨h1, ?_⟩
  have h2 := lvG_ge hα hβ h1.le
  rw [hG] at h2
  have hw1 : ‖w‖ ≤ 1 := hw.trans ((min_le_left _ _).trans (by norm_num))
  have h3 := lvG_le hα hβ hw1
  have hm : 0 < min α β := lt_min hα hβ
  have hsq : ‖gflow (goodField_lv hα hβ) t w‖ ^ 2 ≤ (3 * (α + β) / min α β) * ‖w‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; nlinarith
  calc ‖gflow (goodField_lv hα hβ) t w‖ = Real.sqrt (‖gflow (goodField_lv hα hβ) t w‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((3 * (α + β) / min α β) * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ccst α β * ‖w‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]; rfl

end Energy

section Linear

variable {α β : ℝ}

/-- Linear part of the field. -/
def linf (α β : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (-α * w.2, β * w.1)

/-- Angular speed. -/
noncomputable def omg (α β : ℝ) : ℝ := Real.sqrt (α * β)

lemma omg_pos (hα : 0 < α) (hβ : 0 < β) : 0 < omg α β := Real.sqrt_pos.2 (mul_pos hα hβ)

lemma omg_sq (hα : 0 < α) (hβ : 0 < β) : omg α β ^ 2 = α * β := Real.sq_sqrt (mul_pos hα hβ).le

/-- Linear flow. -/
noncomputable def linflow (α β : ℝ) (t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 * Real.cos (omg α β * t) - α / omg α β * w.2 * Real.sin (omg α β * t),
    β / omg α β * w.1 * Real.sin (omg α β * t) + w.2 * Real.cos (omg α β * t))

@[simp] lemma linflow_zero (w : ℝ × ℝ) : linflow α β 0 w = w := by simp [linflow]

lemma hasDerivAt_linflow (hα : 0 < α) (hβ : 0 < β) (w : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => linflow α β t w) (linf α β (linflow α β t w)) t := by
  have hω := omg_pos hα hβ
  have hω2 := omg_sq hα hβ
  have hc : HasDerivAt (fun t => Real.cos (omg α β * t)) (-Real.sin (omg α β * t) * omg α β) t := by
    have := ((hasDerivAt_id t).const_mul (omg α β)).cos
    simpa using this
  have hs : HasDerivAt (fun t => Real.sin (omg α β * t)) (Real.cos (omg α β * t) * omg α β) t := by
    have := ((hasDerivAt_id t).const_mul (omg α β)).sin
    simpa using this
  have h1 := (hc.const_mul w.1).sub (hs.const_mul (α / omg α β * w.2))
  have h2 := (hs.const_mul (β / omg α β * w.1)).add (hc.const_mul w.2)
  refine (h1.prodMk h2).congr_deriv ?_
  have hne : omg α β ≠ 0 := hω.ne'
  have e1 : α / omg α β * omg α β = α := by field_simp
  have e2 : β / omg α β * omg α β = β := by field_simp
  have e3 : α * (β / omg α β) = omg α β := by
    field_simp; linarith [hω2]
  simp only [linf, linflow]
  ext
  · simp only
    linear_combination (w.1 * Real.sin (omg α β * t)) * e3 - (w.2 * Real.cos (omg α β * t)) * e1
  · simp only
    linear_combination (w.1 * Real.cos (omg α β * t)) * e2 + (w.2 * Real.sin (omg α β * t)) * e3

lemma continuous_linflow (w : ℝ × ℝ) : Continuous fun t => linflow α β t w := by
  unfold linflow; fun_prop

/-- Remainder of the field. -/
lemma lvf_sub_linf (w : ℝ × ℝ) : lvf α β w - linf α β w = (-α * phi w.2, β * phi w.1) := by
  simp only [lvf, linf, phi]; ext <;> simp <;> ring

lemma norm_lvf_sub_linf_le (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) :
    ‖lvf α β w - linf α β w‖ ≤ max α β * ‖w‖ ^ 2 := by
  rw [lvf_sub_linf, norm_prod_eq]
  rw [norm_prod_eq] at hw
  have hu : |w.1| ≤ 1 := (le_max_left _ _).trans hw
  have hv : |w.2| ≤ 1 := (le_max_right _ _).trans hw
  have h1 := phi_le_sq hu
  have h2 := phi_le_sq hv
  have hp1 := phi_nonneg w.1
  have hp2 := phi_nonneg w.2
  have h3 : w.1 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h4 : w.2 ^ 2 ≤ (max |w.1| |w.2|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hM : 0 ≤ max α β := le_max_of_le_left hα.le
  apply max_le
  · rw [abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hp2]
    exact mul_le_mul (le_max_left α β) (h2.trans h4) hp2 hM
  · rw [abs_mul, abs_of_pos hβ, abs_of_nonneg hp1]
    exact mul_le_mul (le_max_right α β) (h1.trans h3) hp1 hM

lemma norm_linf_le (hα : 0 < α) (hβ : 0 < β) (w : ℝ × ℝ) : ‖linf α β w‖ ≤ max α β * ‖w‖ := by
  rw [norm_prod_eq, norm_prod_eq]
  simp only [linf, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos hβ]
  apply max_le
  · exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) (le_max_of_le_left hα.le)
  · exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) (le_max_of_le_left hα.le)

lemma linf_sub (w z : ℝ × ℝ) : linf α β w - linf α β z = linf α β (w - z) := by
  simp only [linf]; ext <;> simp <;> ring

/-- **Flow comparison**: the nonlinear flow is the linear flow up to `O(|w|²)`. -/
theorem flow_sub_linflow_le (hα : 0 < α) (hβ : 0 < β) {w : ℝ × ℝ} (hw : ‖w‖ ≤ r0 α β) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖gflow (goodField_lv hα hβ) t w - linflow α β t w‖ ≤
      ccst α β ^ 2 * ‖w‖ ^ 2 * (Real.exp (max α β * t) - 1) := by
  set F := goodField_lv hα hβ
  set M := max α β
  have hM : 0 < M := lt_max_of_lt_left hα
  set e : ℝ → ℝ × ℝ := fun s => gflow F s w - linflow α β s w
  have hcont : ContinuousOn e (Icc 0 t) :=
    (((continuous_gflow F).comp (continuous_id.prodMk continuous_const)).sub
      (continuous_linflow w)).continuousOn
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt e
      (lvf α β (gflow F s w) - linf α β (linflow α β s w)) (Ici s) s := fun s hs =>
    (hasDerivWithinAt_gflow F w hs.1).sub (hasDerivAt_linflow hα hβ w s).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico 0 t, ‖lvf α β (gflow F s w) - linf α β (linflow α β s w)‖ ≤
      M * ‖e s‖ + M * (ccst α β ^ 2 * ‖w‖ ^ 2) := by
    intro s hs
    obtain ⟨hb1, hb2⟩ := flow_bound hα hβ hw hs.1
    have hsplit : lvf α β (gflow F s w) - linf α β (linflow α β s w) =
        (lvf α β (gflow F s w) - linf α β (gflow F s w)) + linf α β (e s) := by
      simp only [e]; rw [← linf_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_lvf_sub_linf_le hα hβ (hb1.le.trans (by norm_num))
    have h2 := norm_linf_le hα hβ (e s)
    have h3 : ‖gflow F s w‖ ^ 2 ≤ (ccst α β * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb2 2
    have : M * ‖gflow F s w‖ ^ 2 ≤ M * (ccst α β ^ 2 * ‖w‖ ^ 2) := by
      rw [← mul_pow] ; exact mul_le_mul_of_nonneg_left h3 hM.le
    linarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv (δ := 0)
    (by simp [e]) hbound t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hM.ne', sub_zero] at hgr
  simp only [zero_mul, zero_add] at hgr
  calc ‖e t‖ ≤ M * (ccst α β ^ 2 * ‖w‖ ^ 2) / M * (Real.exp (M * t) - 1) := hgr
    _ = _ := by field_simp

end Linear

end NL1

section NL2

open MeasureTheory Filter Set Metric
open scoped NNReal Topology
/-! # Switched positions: nonlinear versus linear -/

section Shift

variable {E : Type*}

lemma zpos_succ_shift (fl : Fin 2 → ℝ → E → E) (w : E) (i : Fin 2) (h : ℕ → ℝ) :
    ∀ n, zpos fl w i h (n + 1) = zpos fl (fl i (h 0) w) (i + 1) (tail h) n
  | 0 => by simp [zpos]
  | n + 1 => by
    rw [zpos, zpos_succ_shift fl w i h n, zpos, st_succ]
    rfl

lemma zpos_add_two (fl : Fin 2 → ℝ → E → E) (w : E) (i : Fin 2) (h : ℕ → ℝ) (n : ℕ) :
    zpos fl w i h (n + 2) = zpos fl (zpos fl w i h 2) i (tail (tail h)) n := by
  rw [show n + 2 = (n + 1) + 1 from rfl, zpos_succ_shift, zpos_succ_shift, fin2_add_one_add_one]
  simp [zpos, tail, st]

end Shift

section Pos

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

/-- The nonlinear flows. -/
noncomputable def nfl (j : Fin 2) : ℝ → ℝ × ℝ → ℝ × ℝ := gflow (goodField_lv (hα j) (hβ j))

/-- The linear flows. -/
noncomputable def lfl (α β : Fin 2 → ℝ) (j : Fin 2) : ℝ → ℝ × ℝ → ℝ × ℝ := linflow (α j) (β j)

/-- Bound for the linear flow. -/
noncomputable def lb (α β : ℝ) : ℝ := 1 + α / omg α β + β / omg α β

omit hα hβ in
lemma norm_linflow_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) (w : ℝ × ℝ) :
    ‖linflow a b t w‖ ≤ lb a b * ‖w‖ := by
  have hω := omg_pos ha hb
  rw [norm_prod_eq, norm_prod_eq]
  set M := max |w.1| |w.2|
  have h1 : |w.1| ≤ M := le_max_left _ _
  have h2 : |w.2| ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have hc := Real.abs_cos_le_one (omg a b * t)
  have hs := Real.abs_sin_le_one (omg a b * t)
  have hao : 0 ≤ a / omg a b := by positivity
  have hbo : 0 ≤ b / omg a b := by positivity
  simp only [linflow, lb]
  apply max_le
  · calc |w.1 * Real.cos (omg a b * t) - a / omg a b * w.2 * Real.sin (omg a b * t)|
        ≤ |w.1| * |Real.cos (omg a b * t)| + a / omg a b * |w.2| * |Real.sin (omg a b * t)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hao]
      _ ≤ M * 1 + a / omg a b * M * 1 := by gcongr
      _ ≤ (1 + a / omg a b + b / omg a b) * M := by nlinarith
  · calc |b / omg a b * w.1 * Real.sin (omg a b * t) + w.2 * Real.cos (omg a b * t)|
        ≤ b / omg a b * |w.1| * |Real.sin (omg a b * t)| + |w.2| * |Real.cos (omg a b * t)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hbo]
      _ ≤ b / omg a b * M * 1 + M * 1 := by gcongr
      _ ≤ (1 + a / omg a b + b / omg a b) * M := by nlinarith

lemma linflow_sub (a b t : ℝ) (w z : ℝ × ℝ) : linflow a b t w - linflow a b t z = linflow a b t (w -
    z) := by
  simp only [linflow]; ext <;> simp <;> ring

lemma linflow_smul (a b t c : ℝ) (w : ℝ × ℝ) : linflow a b t (c • w) = c • linflow a b t w := by
  simp only [linflow]; ext <;> simp <;> ring

lemma ccst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < ccst a b := by
  unfold ccst; apply Real.sqrt_pos.2; have := lt_min ha hb; positivity

lemma lb_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < lb a b := by
  unfold lb; have := omg_pos ha hb; positivity

/-- **Positions comparison** for fixed nonnegative holding times. -/
theorem zpos_compare (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (i : Fin 2) :
    ∀ n, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ w : ℝ × ℝ, ‖w‖ ≤ δ →
      ‖zpos (nfl hα hβ) w i h n‖ ≤ C * ‖w‖ ∧
        ‖zpos (nfl hα hβ) w i h n - zpos (lfl α β) w i h n‖ ≤ C * ‖w‖ ^ 2
  | 0 => ⟨1, 1, one_pos, one_pos, fun w _ => by simp [zpos]⟩
  | n + 1 => by
    obtain ⟨C, δ, hC, hδ, H⟩ := zpos_compare h hh i n
    set j := st i n
    have ha := hα j
    have hb := hβ j
    set τ := h n
    set M := max (α j) (β j)
    have hr0 := r0_pos ha hb
    have hcc := ccst_pos ha hb
    have hlb := lb_pos ha hb
    have hE : 0 ≤ Real.exp (M * τ) - 1 := by
      have : 0 ≤ M * τ := mul_nonneg (le_max_of_le_left ha.le) (hh n)
      linarith [Real.add_one_le_exp (M * τ)]
    refine ⟨max (ccst (α j) (β j) * C) (ccst (α j) (β j) ^ 2 * C ^ 2 * (Real.exp (M * τ) - 1) +
      lb (α j) (β j) * C), min δ (r0 (α j) (β j) / C), lt_max_of_lt_left (by positivity),
      lt_min hδ (by positivity), fun w hw => ?_⟩
    have hwδ : ‖w‖ ≤ δ := hw.trans (min_le_left _ _)
    obtain ⟨H1, H2⟩ := H w hwδ
    set W := zpos (nfl hα hβ) w i h n
    set Y := zpos (lfl α β) w i h n
    have hWr : ‖W‖ ≤ r0 (α j) (β j) := by
      have := hw.trans (min_le_right _ _)
      calc ‖W‖ ≤ C * ‖w‖ := H1
        _ ≤ C * (r0 (α j) (β j) / C) := by gcongr
        _ = r0 (α j) (β j) := by field_simp
    have hzW : zpos (nfl hα hβ) w i h (n + 1) = gflow (goodField_lv ha hb) τ W := rfl
    have hzY : zpos (lfl α β) w i h (n + 1) = linflow (α j) (β j) τ Y := rfl
    obtain ⟨-, hfb⟩ := flow_bound ha hb hWr (hh n)
    have hcmp := flow_sub_linflow_le ha hb hWr (hh n)
    rw [hzW, hzY]
    constructor
    · calc ‖gflow (goodField_lv ha hb) τ W‖ ≤ ccst (α j) (β j) * ‖W‖ := hfb
        _ ≤ ccst (α j) (β j) * (C * ‖w‖) := by gcongr
        _ = ccst (α j) (β j) * C * ‖w‖ := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have hsplit : gflow (goodField_lv ha hb) τ W - linflow (α j) (β j) τ Y =
          (gflow (goodField_lv ha hb) τ W - linflow (α j) (β j) τ W) + linflow (α j) (β j) τ (W -
              Y) := by
        rw [← linflow_sub]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h3 := norm_linflow_le ha hb τ (W - Y)
      have h4 : ‖W‖ ^ 2 ≤ C ^ 2 * ‖w‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) H1 2
      calc ‖gflow (goodField_lv ha hb) τ W - linflow (α j) (β j) τ W‖ +
            ‖linflow (α j) (β j) τ (W - Y)‖
          ≤ ccst (α j) (β j) ^ 2 * ‖W‖ ^ 2 * (Real.exp (M * τ) - 1) + lb (α j) (β j) * ‖W - Y‖ :=
            add_le_add hcmp h3
        _ ≤ ccst (α j) (β j) ^ 2 * (C ^ 2 * ‖w‖ ^ 2) * (Real.exp (M * τ) - 1) +
            lb (α j) (β j) * (C * ‖w‖ ^ 2) := by gcongr
        _ = (ccst (α j) (β j) ^ 2 * C ^ 2 * (Real.exp (M * τ) - 1) + lb (α j) (β j) * C) * ‖w‖ ^
            2 := by
            ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

end Pos

section Rep

lemma omg_eq {a b : ℝ} (ha : 0 ≤ a) : omg a b = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b

lemma div_omg_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a / omg a b = Real.sqrt a / Real.sqrt b := by
  rw [omg_eq ha.le]
  have h1 := Real.sqrt_pos.2 ha
  have h2 := Real.sqrt_pos.2 hb
  rw [div_eq_div_iff (by positivity) h2.ne']
  have := Real.mul_self_sqrt ha.le
  nlinarith

lemma div_omg_eq' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b / omg a b = Real.sqrt b / Real.sqrt a :=
    by
  rw [show omg a b = omg b a by unfold omg; rw [mul_comm]]
  exact div_omg_eq hb ha

/-- Normalised coordinates of a state. -/
noncomputable def Nm (a b : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (Real.sqrt b * w.1, Real.sqrt a * w.2)

lemma Nm_linflow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) (w : ℝ × ℝ) :
    Nm a b (linflow a b t w) = (rot (omg a b * t)).act (Nm a b w) := by
  have h1 := Real.sqrt_pos.2 ha
  have h2 := Real.sqrt_pos.2 hb
  simp only [Nm, linflow, rot, M2.act, div_omg_eq ha hb, div_omg_eq' ha hb]
  ext
  · simp only; field_simp; ring
  · simp only; field_simp

lemma Nm_linflow' {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (t : ℝ)
    (w : ℝ × ℝ) :
    Nm a b (linflow a' b' t w) = (Bm (Real.sqrt a * Real.sqrt b' / (Real.sqrt b * Real.sqrt a'))
      (omg a' b' * t)).act (Nm a b w) := by
  have h1 := Real.sqrt_pos.2 ha
  have h2 := Real.sqrt_pos.2 hb
  have h3 := Real.sqrt_pos.2 ha'
  have h4 := Real.sqrt_pos.2 hb'
  simp only [Nm, linflow, Bm, M2.act, div_omg_eq ha' hb', div_omg_eq' ha' hb']
  ext
  · simp only; field_simp; ring
  · simp only; field_simp

end Rep

section RepZ

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

/-- The switching ratio for the cycle starting in state `i`. -/
noncomputable def sR (α β : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  Real.sqrt (α i) * Real.sqrt (β (i + 1)) / (Real.sqrt (β i) * Real.sqrt (α (i + 1)))

include hα hβ in
/-- **Linear positions are the cycle products** in normalised coordinates. -/
theorem Nm_zpos_lfl (i : Fin 2) :
    ∀ n h w, Nm (α i) (β i) (zpos (lfl α β) w i h (2 * n)) =
      (Pm (sR α β i) (omg (α i) (β i)) (omg (α (i + 1)) (β (i + 1))) n h).act (Nm (α i) (β i) w)
  | 0, h, w => by simp [zpos, Pm]
  | n + 1, h, w => by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, zpos_add_two, Nm_zpos_lfl i n (tail (tail h)),
      Pm, M2.act_mul]
    congr 1
    change Nm (α i) (β i) (lfl α β (st i 1) (h 1) (lfl α β (st i 0) (h 0) w)) = _
    have hst1 : st i 1 = i + 1 := by simp [st]
    rw [st_zero, hst1]
    simp only [lfl, Mc]
    rw [M2.act_mul, Nm_linflow' (hα i) (hβ i) (hα _) (hβ _), Nm_linflow (hα i) (hβ i)]
    rfl

end RepZ

section Ratio

/-- Quadratic part of the first integral. -/
noncomputable def Qe (a b : ℝ) (w : ℝ × ℝ) : ℝ := (b * w.1 ^ 2 + a * w.2 ^ 2) / 2

lemma Qe_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ × ℝ) : Qe a b w = en (Nm a b w) ^ 2 / 2 := by
  rw [en_sq]; simp only [Qe, Nm]
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

lemma continuous_Qe (a b : ℝ) : Continuous (Qe a b) := by unfold Qe; fun_prop

lemma Qe_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < Qe a b w := by
  unfold Qe
  by_contra h
  push Not at h
  have hb1 : 0 ≤ b * w.1 ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  have ha2 : 0 ≤ a * w.2 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have h1' : b * w.1 ^ 2 = 0 := by linarith
  have h2' : a * w.2 ^ 2 = 0 := by linarith
  have e1 : w.1 = 0 := by
    rcases mul_eq_zero.1 h1' with h | h
    · linarith
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  have e2 : w.2 = 0 := by
    rcases mul_eq_zero.1 h2' with h | h
    · linarith
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  exact hw (Prod.ext e1 e2)

lemma abs_phi_sub_sq_le {s : ℝ} (hs : |s| ≤ 1) : |phi s - s ^ 2 / 2| ≤ 2 / 9 * |s| ^ 3 := by
  have := Real.exp_bound hs (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, pow_zero,
    pow_one, Nat.succ_eq_add_one, zero_add, Nat.cast_ofNat, Nat.mul_one, Nat.cast_mul] at this
  unfold phi
  norm_num at this
  calc |Real.exp s - 1 - s - s ^ 2 / 2| = |Real.exp s - (1 + s + s ^ 2 / 2)| := by ring_nf
    _ ≤ |s| ^ 3 * (4 / 18) := by convert this using 2; norm_num
    _ = 2 / 9 * |s| ^ 3 := by ring

lemma abs_lvG_sub_Qe_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) :
    |lvG a b w - Qe a b w| ≤ 2 / 9 * (a + b) * ‖w‖ ^ 3 := by
  rw [norm_prod_eq] at hw ⊢
  have hu : |w.1| ≤ 1 := (le_max_left _ _).trans hw
  have hv : |w.2| ≤ 1 := (le_max_right _ _).trans hw
  have h1 := abs_phi_sub_sq_le hu
  have h2 := abs_phi_sub_sq_le hv
  have h3 : |w.1| ^ 3 ≤ (max |w.1| |w.2|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 3
  have h4 : |w.2| ^ 3 ≤ (max |w.1| |w.2|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _)
      3
  have heq : lvG a b w - Qe a b w = b * (phi w.1 - w.1 ^ 2 / 2) + a * (phi w.2 - w.2 ^ 2 / 2) := by
    simp only [lvG, Qe]; ring
  rw [heq]
  calc |b * (phi w.1 - w.1 ^ 2 / 2) + a * (phi w.2 - w.2 ^ 2 / 2)|
      ≤ b * |phi w.1 - w.1 ^ 2 / 2| + a * |phi w.2 - w.2 ^ 2 / 2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ ≤ b * (2 / 9 * (max |w.1| |w.2|) ^ 3) + a * (2 / 9 * (max |w.1| |w.2|) ^ 3) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = 2 / 9 * (a + b) * (max |w.1| |w.2|) ^ 3 := by ring

end Ratio

section Limit

lemma Qe_smul (a b c : ℝ) (w : ℝ × ℝ) : Qe a b (c • w) = c ^ 2 * Qe a b w := by
  simp only [Qe, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma lvG_div_sq_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℕ → ℝ × ℝ} {s : ℕ → ℝ}
    (hs : ∀ m, 0 < s m) (hs0 : Tendsto s atTop (𝓝 0)) {y : ℝ × ℝ}
    (hz : Tendsto (fun m => (s m)⁻¹ • z m) atTop (𝓝 y)) :
    Tendsto (fun m => lvG a b (z m) / s m ^ 2) atTop (𝓝 (Qe a b y)) := by
  set A := fun m => (s m)⁻¹ • z m with hA
  have hzA : ∀ m, z m = s m • A m := by
    intro m; simp only [hA, smul_smul, mul_inv_cancel₀ (hs m).ne', one_smul]
  have hQA : Tendsto (fun m => Qe a b (A m)) atTop (𝓝 (Qe a b y)) :=
    ((continuous_Qe a b).tendsto y).comp hz
  have hzt : Tendsto z atTop (𝓝 0) := by
    have : Tendsto (fun m => s m • A m) atTop (𝓝 ((0 : ℝ) • y)) := hs0.smul hz
    rw [zero_smul] at this
    exact this.congr (fun m => (hzA m).symm)
  have hnA : Tendsto (fun m => ‖A m‖ ^ 3) atTop (𝓝 (‖y‖ ^ 3)) := (hz.norm).pow 3
  have hbound : Tendsto (fun m => 2 / 9 * (a + b) * (s m * ‖A m‖ ^ 3)) atTop (𝓝 0) := by
    have := (hs0.mul hnA).const_mul (2 / 9 * (a + b))
    simpa using this
  have hev : ∀ᶠ m in atTop, ‖z m‖ ≤ 1 := by
    have := hzt.norm
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  have hdiff : Tendsto (fun m => lvG a b (z m) / s m ^ 2 - Qe a b (A m)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hbound
    filter_upwards [hev] with m hm
    have hsm := hs m
    have hQ : Qe a b (z m) = s m ^ 2 * Qe a b (A m) := by rw [hzA m, Qe_smul]
    have e1 : lvG a b (z m) / s m ^ 2 - Qe a b (A m) = (lvG a b (z m) - Qe a b (z m)) / s m ^ 2 :=
        by
      rw [hQ]; field_simp
    rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < s m ^ 2)]
    have h2 := abs_lvG_sub_Qe_le ha hb hm
    rw [div_le_iff₀ (by positivity)]
    have h3 : ‖z m‖ ^ 3 = s m ^ 3 * ‖A m‖ ^ 3 := by
      rw [hzA m, norm_smul, Real.norm_eq_abs, abs_of_pos hsm, mul_pow]
    calc |lvG a b (z m) - Qe a b (z m)| ≤ 2 / 9 * (a + b) * ‖z m‖ ^ 3 := h2
      _ = 2 / 9 * (a + b) * (s m * ‖A m‖ ^ 3) * s m ^ 2 := by rw [h3]; ring
  have := hdiff.add hQA
  simpa using this

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

lemma zpos_lfl_smul (i : Fin 2) (h : ℕ → ℝ) (c : ℝ) :
    ∀ n w, zpos (lfl α β) (c • w) i h n = c • zpos (lfl α β) w i h n
  | 0, w => rfl
  | n + 1, w => by
    change linflow _ _ _ (zpos (lfl α β) (c • w) i h n) = c • linflow _ _ _ (zpos (lfl α β) w i h n)
    rw [zpos_lfl_smul i h c n w, linflow_smul]

lemma continuous_zpos_lfl (i : Fin 2) (h : ℕ → ℝ) :
    ∀ n, Continuous fun w => zpos (lfl α β) w i h n
  | 0 => continuous_id
  | n + 1 => by
    have ih := continuous_zpos_lfl i h n
    change Continuous fun w => linflow _ _ _ (zpos (lfl α β) w i h n)
    unfold linflow
    fun_prop

include hα hβ in
/-- **Ratio convergence.** -/
theorem ratio_tendsto (i : Fin 2) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (n : ℕ) {w : ℕ → ℝ × ℝ}
    (hw0 : ∀ m, w m ≠ 0) (hwt : Tendsto w atTop (𝓝 0)) {d : ℝ × ℝ} (hd : d ≠ 0)
    (hdir : Tendsto (fun m => ‖w m‖⁻¹ • w m) atTop (𝓝 d)) :
    Tendsto (fun m => lvG (α i) (β i) (zpos (nfl hα hβ) (w m) i h n) / lvG (α i) (β i) (w m)) atTop
      (𝓝 (Qe (α i) (β i) (zpos (lfl α β) d i h n) / Qe (α i) (β i) d)) := by
  set s := fun m => ‖w m‖ with hsdef
  have hs : ∀ m, 0 < s m := fun m => norm_pos_iff.2 (hw0 m)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := hwt.norm; rw [norm_zero] at this; exact this
  obtain ⟨C, δ, hC, hδ, H⟩ := zpos_compare hα hβ h hh i n
  -- directions of the nonlinear positions
  have hB : Tendsto (fun m => zpos (lfl α β) ((s m)⁻¹ • w m) i h n) atTop (𝓝 (zpos (lfl α β) d i h
      n)) :=
    ((continuous_zpos_lfl i h n).tendsto d).comp hdir
  have hAB : Tendsto (fun m => (s m)⁻¹ • zpos (nfl hα hβ) (w m) i h n -
      zpos (lfl α β) ((s m)⁻¹ • w m) i h n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hs0.const_mul C)
    have hev : ∀ᶠ m in atTop, s m ≤ δ := hs0.eventually (ge_mem_nhds hδ)
    filter_upwards [hev] with m hm
    rw [zpos_lfl_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hs m)]
    have := (H (w m) hm).2
    rw [inv_mul_le_iff₀ (hs m)]
    calc ‖zpos (nfl hα hβ) (w m) i h n - zpos (lfl α β) (w m) i h n‖ ≤ C * ‖w m‖ ^ 2 := this
      _ = s m * (C * s m) := by simp only [hsdef]; ring
  have hA : Tendsto (fun m => (s m)⁻¹ • zpos (nfl hα hβ) (w m) i h n) atTop
      (𝓝 (zpos (lfl α β) d i h n)) := by
    have := hAB.add hB
    simpa using this
  have hnum := lvG_div_sq_tendsto (hα i) (hβ i) hs hs0 hA
  have hden := lvG_div_sq_tendsto (hα i) (hβ i) hs hs0 hdir
  have hQd := Qe_pos (hα i) (hβ i) hd
  have := hnum.div hden hQd.ne'
  refine this.congr (fun m => ?_)
  have hsm := hs m
  simp only [Pi.div_apply]
  field_simp

end Limit

section Contract

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

/-- Lower bound for switching ratios of the first integrals. -/
noncomputable def mrat (α β : Fin 2 → ℝ) : ℝ :=
  min (min (α 1 / α 0) (α 0 / α 1)) (min (β 1 / β 0) (β 0 / β 1))

include hα hβ in
lemma mrat_pos : 0 < mrat α β := by
  unfold mrat
  have := hα 0; have := hα 1; have := hβ 0; have := hβ 1
  apply lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

lemma phi_pos {s : ℝ} (hs : s ≠ 0) : 0 < phi s := by
  unfold phi; linarith [Real.add_one_lt_exp hs]

include hα hβ in
lemma lvG_pos (j : Fin 2) {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < lvG (α j) (β j) w := by
  unfold lvG
  by_cases h1 : w.1 = 0
  · have h2 : w.2 ≠ 0 := fun h2 => hw (Prod.ext h1 h2)
    have := phi_pos h2; have := phi_nonneg w.1; have := hα j; have := hβ j; positivity
  · have := phi_pos h1; have := phi_nonneg w.2; have := hα j; have := hβ j; positivity

include hα hβ in
lemma lvG_switch_ge (j : Fin 2) (w : ℝ × ℝ) :
    mrat α β * lvG (α j) (β j) w ≤ lvG (α (j + 1)) (β (j + 1)) w := by
  have hp1 := phi_nonneg w.1
  have hp2 := phi_nonneg w.2
  have hmα : mrat α β ≤ α (j + 1) / α j := by
    unfold mrat
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hmβ : mrat α β ≤ β (j + 1) / β j := by
    unfold mrat
    fin_cases j
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have ha := hα j
  have hb := hβ j
  rw [le_div_iff₀ ha] at hmα
  rw [le_div_iff₀ hb] at hmβ
  unfold lvG
  nlinarith [mul_le_mul_of_nonneg_right hmα hp2, mul_le_mul_of_nonneg_right hmβ hp1]

lemma gflow_lvG (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (j : Fin 2) (t : ℝ) (w : ℝ × ℝ) :
    lvG (α j) (β j) (nfl hα hβ j t w) = lvG (α j) (β j) w := by
  rcases le_total 0 t with ht | ht
  · exact gflow_G _ w ht
  · simp [nfl, gflow_of_nonpos _ ht]

include hα hβ in
lemma lvG_zpos_ge (w : ℝ × ℝ) (i : Fin 2) (h : ℕ → ℝ) :
    ∀ n, mrat α β ^ n * lvG (α i) (β i) w ≤ lvG (α (st i n)) (β (st i n)) (zpos (nfl hα hβ) w i h n)
  | 0 => by simp [zpos]
  | n + 1 => by
    have ih := lvG_zpos_ge w i h n
    have hst : st i (n + 1) = st i n + 1 := by
      rw [st_succ]; unfold st; ext; simp only [Fin.val_add]; omega
    rw [hst]
    have h1 := lvG_switch_ge hα hβ (st i n) (zpos (nfl hα hβ) w i h (n + 1))
    have h2 : zpos (nfl hα hβ) w i h (n + 1) = nfl hα hβ (st i n) (h n) (zpos (nfl hα hβ) w i h
        n) := rfl
    rw [h2, gflow_lvG hα hβ] at h1
    rw [h2, pow_succ]
    have hm := mrat_pos hα hβ
    nlinarith

lemma st_two_mul (i : Fin 2) (N : ℕ) : st i (2 * N) = i := by
  unfold st; ext; simp

lemma measurable_zpos_nfl (w : ℝ × ℝ) (i : Fin 2) (n : ℕ) :
    Measurable fun h : ℕ → ℝ => zpos (nfl hα hβ) w i h n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hc : Continuous fun p : ℝ × (ℝ × ℝ) => nfl hα hβ (st i n) p.1 p.2 :=
      continuous_gflow (goodField_lv (hα (st i n)) (hβ (st i n)))
    have := hc.measurable.comp ((measurable_pi_apply n).prodMk ih)
    exact this

end Contract

section NLContract

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

include hα hβ in
lemma sR_pos (i : Fin 2) : 0 < sR α β i := by
  unfold sR
  have := Real.sqrt_pos.2 (hα i); have := Real.sqrt_pos.2 (hβ i)
  have := Real.sqrt_pos.2 (hα (i + 1)); have := Real.sqrt_pos.2 (hβ (i + 1))
  positivity

/-- The block integrand. -/
noncomputable def Fb (α β : Fin 2 → ℝ) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (i : Fin 2) (N : ℕ)
    (θ : ℝ) (w : ℝ × ℝ) (h : ℕ → ℝ) : ℝ :=
  Real.exp (-(θ / 2) * Real.log (lvG (α i) (β i) (zpos (nfl hα hβ) w i h (2 * N)) / lvG (α i) (β i)
      w))

lemma Fb_le {i : Fin 2} {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {w : ℝ × ℝ} (hw : w ≠ 0) (h : ℕ → ℝ) :
    Fb α β hα hβ i N θ w h ≤ Real.exp (-(θ / 2) * ((2 * N : ℕ) * Real.log (mrat α β))) := by
  unfold Fb
  apply Real.exp_le_exp.2
  have hG := lvG_pos hα hβ i hw
  have h1 := lvG_zpos_ge hα hβ w i h (2 * N)
  rw [st_two_mul] at h1
  have hm := mrat_pos hα hβ
  have hr : mrat α β ^ (2 * N) ≤ lvG (α i) (β i) (zpos (nfl hα hβ) w i h (2 * N)) / lvG (α i) (β i)
      w := by
    rw [le_div_iff₀ hG]; exact h1
  have hlog := Real.log_le_log (pow_pos hm _) hr
  rw [Real.log_pow] at hlog
  nlinarith

lemma Fb_nonneg (i : Fin 2) (N : ℕ) (θ : ℝ) (w : ℝ × ℝ) (h : ℕ → ℝ) : 0 ≤ Fb α β hα hβ i N θ w h :=
  (Real.exp_pos _).le

lemma measurable_Fb (i : Fin 2) (N : ℕ) (θ : ℝ) (w : ℝ × ℝ) : Measurable (Fb α β hα hβ i N θ w) :=
    by
  unfold Fb
  have hz := measurable_zpos_nfl hα hβ w i (2 * N)
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  exact (measurable_const.mul ((hc.measurable.comp hz).div_const _).log).exp

/-- **Nonlinear block contraction near the equilibrium.** -/
theorem nl_contract {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) (hs1 : sR α β i ≠ 1) :
    ∃ N : ℕ, ∃ θ δ ρ' : ℝ, 0 < θ ∧ 0 < δ ∧ ρ' < 1 ∧ ∀ w : ℝ × ℝ, w ≠ 0 → ‖w‖ ≤ δ →
      ∫ h, Fb α β hα hβ i N θ w h ∂refMeasure k i ≤ ρ' := by
  obtain ⟨N, θ, ρ, hθ, hρ, hlin⟩ := lin_contract hk i (sR_pos hα hβ i) hs1
    (omg_pos (hα i) (hβ i)) (omg_pos (hα (i + 1)) (hβ (i + 1)))
  refine ⟨N, θ, ?_⟩
  set ρ' := (1 + ρ) / 2
  suffices H : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ × ℝ, w ≠ 0 → ‖w‖ ≤ δ → ∫ h, Fb α β hα hβ i N θ w h
      ∂refMeasure k i ≤ ρ' by
    obtain ⟨δ, hδ, hH⟩ := H
    exact ⟨δ, ρ', hθ, hδ, by change (1 + ρ) / 2 < 1; linarith, hH⟩
  by_contra hcon
  push Not at hcon
  choose w hw0 hwδ hwF using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity)
  have hwt : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) hwδ tendsto_one_div_add_atTop_nhds_zero_nat
  have hsph : ∀ m, ‖w m‖⁻¹ • w m ∈ sphere (0 : ℝ × ℝ) 1 := by
    intro m
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.2 (hw0 m))]
  obtain ⟨d, hd, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).tendsto_subseq hsph
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hd; exact zero_ne_one hd
  set w' := w ∘ φ
  have hw't : Tendsto w' atTop (𝓝 0) := hwt.comp hφ.tendsto_atTop
  -- the limit integrand
  set Pm' := fun h => Pm (sR α β i) (omg (α i) (β i)) (omg (α (i + 1)) (β (i + 1))) N h
  have hNd : Nm (α i) (β i) d ≠ 0 := by
    intro h0
    apply hd0
    have h1 : Real.sqrt (β i) * d.1 = 0 := congrArg Prod.fst h0
    have h2 : Real.sqrt (α i) * d.2 = 0 := congrArg Prod.snd h0
    have hb := Real.sqrt_pos.2 (hβ i)
    have ha := Real.sqrt_pos.2 (hα i)
    exact Prod.ext (by simpa [hb.ne'] using h1) (by simpa [ha.ne'] using h2)
  obtain ⟨ψ, hψ⟩ := exists_polar hNd
  set Flim := fun h : ℕ → ℝ => Real.exp (-θ * Real.log (en ((Pm' h).act (uvec ψ))))
  have hconv : Tendsto (fun m => ∫ h, Fb α β hα hβ i N θ (w' m) h ∂refMeasure k i) atTop
      (𝓝 (∫ h, Flim h ∂refMeasure k i)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (-(θ / 2) * ((2 * N : ℕ) * Real.log (mrat α β))))
      (fun m => (measurable_Fb hα hβ i N θ (w' m)).aestronglyMeasurable) (integrable_const _)
      (fun m => Filter.Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Fb_nonneg hα hβ i N θ _ h)]
        exact Fb_le hα hβ hθ (hw0 _) h) ?_
    filter_upwards [ae_good hk i] with h hg
    have hh : ∀ n, 0 ≤ h n := fun n => (hg.1 n).le
    have hrt := ratio_tendsto hα hβ i h hh (2 * N) (fun m => hw0 (φ m)) hw't hd0 hlim
    -- identify the limit
    have hy : Nm (α i) (β i) (zpos (lfl α β) d i h (2 * N)) = (Pm' h).act (Nm (α i) (β i) d) :=
      Nm_zpos_lfl hα hβ i N h d
    have hdet := det_Pm (s := sR α β i) (ωa := omg (α i) (β i)) (ωb := omg (α (i + 1)) (β (i + 1)))
      (sR_pos hα hβ i).ne' N h
    have hPu := en_pos (en_act_ne_zero hdet (uvec_ne_zero ψ))
    have hNdpos := en_pos hNd
    have hratio : Qe (α i) (β i) (zpos (lfl α β) d i h (2 * N)) / Qe (α i) (β i) d =
        en ((Pm' h).act (uvec ψ)) ^ 2 := by
      rw [Qe_eq (hα i).le (hβ i).le, Qe_eq (hα i).le (hβ i).le, hy]
      conv_lhs => rw [hψ]
      rw [M2.act_smul, en_smul, abs_of_pos hNdpos, en_smul, abs_of_pos hNdpos, en_uvec]
      field_simp
    rw [hratio] at hrt
    have hpos : 0 < en ((Pm' h).act (uvec ψ)) ^ 2 := by positivity
    have hlog := ((Real.continuousAt_log hpos.ne').tendsto).comp hrt
    have hexp := (Real.continuous_exp.tendsto _).comp (hlog.const_mul (-(θ / 2)))
    refine hexp.congr' (Filter.Eventually.of_forall fun m => rfl) |>.trans ?_
    simp only [Flim, Real.log_pow]
    apply le_of_eq; congr 2; push_cast; ring
  have hle : ∫ h, Flim h ∂refMeasure k i ≤ ρ := hlin ψ
  have hge : ρ' ≤ ∫ h, Flim h ∂refMeasure k i :=
    ge_of_tendsto hconv (Filter.Eventually.of_forall fun m => (hwF (φ m)).le)
  have : ρ' = (1 + ρ) / 2 := rfl
  linarith

end NLContract

end NL2

section M1

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # Markov property of the holding-time sequence at a fixed index -/

lemma shiftSeq_zero (h : ℕ → ℝ) : shiftSeq h 0 = h := by funext n; simp [shiftSeq]

lemma shiftSeq_cons_succ (x : ℝ) (g : ℕ → ℝ) (M : ℕ) : shiftSeq (cons x g) (M + 1) = shiftSeq g M :=
    by
  funext n; simp only [shiftSeq]; rw [show M + 1 + n = (M + n) + 1 by omega]; rfl

lemma measurable_shiftSeq (M : ℕ) : Measurable fun h : ℕ → ℝ => shiftSeq h M := by
  rw [measurable_pi_iff]; intro n; exact measurable_pi_apply _

/-- **Markov property at a fixed index.** -/
theorem lintegral_shift (k : Fin 2 → ℝ) :
    ∀ (M : ℕ) (i : Fin 2) (G : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞), Measurable (Function.uncurry G) →
      (∀ h h' g, (∀ n < M, h n = h' n) → G h g = G h' g) →
      ∫⁻ h, G h (shiftSeq h M) ∂refMeasure k i =
        ∫⁻ h, ∫⁻ g, G h g ∂refMeasure k (st i M) ∂refMeasure k i
  | 0, i, G, hG, hdep => by
    simp only [shiftSeq_zero, st_zero]
    have h1 : ∀ h, G h h = G 0 h := fun h => hdep h 0 h (fun n hn => absurd hn (Nat.not_lt_zero n))
    have h2 : ∀ h g, G h g = G 0 g := fun h g => hdep h 0 g (fun n hn => absurd hn (Nat.not_lt_zero
        n))
    simp_rw [h1, h2]
    rw [lintegral_const, measure_univ, mul_one]
  | M + 1, i, G, hG, hdep => by
    have hm1 : Measurable fun h : ℕ → ℝ => G h (shiftSeq h (M + 1)) :=
      hG.comp (measurable_id.prodMk (measurable_shiftSeq (M + 1)))
    rw [lintegral_refMeasure k i _ hm1]
    simp_rw [shiftSeq_cons_succ]
    have hIH : ∀ x : ℝ, ∫⁻ g', G (cons x g') (shiftSeq g' M) ∂refMeasure k (i + 1) =
        ∫⁻ g', ∫⁻ g, G (cons x g') g ∂refMeasure k (st (i + 1) M) ∂refMeasure k (i + 1) := by
      intro x
      refine lintegral_shift k M (i + 1) (fun h g => G (cons x h) g) ?_ ?_
      · exact hG.comp ((measurable_cons.comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)
      · intro h h' g hhh
        apply hdep
        intro n hn
        cases n with
        | zero => rfl
        | succ n => exact hhh n (by omega)
    simp_rw [hIH]
    have hm2 : Measurable fun h : ℕ → ℝ => ∫⁻ g, G h g ∂refMeasure k (st i (M + 1)) :=
      hG.lintegral_prod_right'
    rw [lintegral_refMeasure k i _ hm2, st_succ]

lemma zpos_add {E : Type*} (fl : Fin 2 → ℝ → E → E) (w : E) (i : Fin 2) (h : ℕ → ℝ) (a : ℕ) :
    ∀ b, zpos fl w i h (a + b) = zpos fl (zpos fl w i h a) (st i a) (shiftSeq h a) b
  | 0 => rfl
  | b + 1 => by
    rw [← add_assoc, zpos, zpos_add fl w i h a b, zpos, st_add]
    rfl

end M1

section P1E

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # Exponential moments of block durations; dependence on finitely many coordinates -/

lemma jt_dep {h h' : ℕ → ℝ} {n : ℕ} (hh : ∀ m < n, h m = h' m) : jt h n = jt h' n := by
  unfold jt; exact Finset.sum_congr rfl fun m hm => hh m (Finset.mem_range.1 hm)

lemma zpos_dep {E : Type*} (fl : Fin 2 → ℝ → E → E) (w : E) (i : Fin 2) {h h' : ℕ → ℝ} :
    ∀ {n : ℕ}, (∀ m < n, h m = h' m) → zpos fl w i h n = zpos fl w i h' n
  | 0, _ => rfl
  | n + 1, hh => by
    change fl _ (h n) (zpos fl w i h n) = fl _ (h' n) (zpos fl w i h' n)
    rw [hh n (Nat.lt_succ_self n), zpos_dep fl w i (fun m hm => hh m (Nat.lt_succ_of_lt hm))]

lemma lintegral_exp_mul_expLaw {k c : ℝ} (hk : 0 < k) (hc : c < k) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂expLaw k = ENNReal.ofReal (k / (k - c)) := by
  rw [expLaw_of_pos hk, lintegral_expDist _ (by fun_prop), ← setLIntegral_congr Ioi_ae_eq_Ici]
  have hkc : 0 < k - c := by linarith
  have : ∀ x : ℝ, ENNReal.ofReal (k * Real.exp (-(k * x))) * ENNReal.ofReal (Real.exp (c * x)) =
      ENNReal.ofReal (k / (k - c)) * ENNReal.ofReal ((k - c) * Real.exp (-((k - c) * x))) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -((k - c) * x) = -(k * x) + c * x by ring, Real.exp_add]
    field_simp
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioi_exp (t := 0) hkc]
  simp

/-- The worst ratio `k / (k - c)`. -/
noncomputable def qq (k : Fin 2 → ℝ) (c : ℝ) : ℝ := max (k 0 / (k 0 - c)) (k 1 / (k 1 - c))

lemma lintegral_exp_jt {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ j, c < k j) : ∀ (n : ℕ) (i : Fin 2),
    ∫⁻ h, ENNReal.ofReal (Real.exp (c * jt h n)) ∂refMeasure k i ≤ ENNReal.ofReal (qq k c ^ n)
  | 0, i => by simp
  | n + 1, i => by
    rw [lintegral_refMeasure k i _ (by fun_prop)]
    have hpt : ∀ x g, ENNReal.ofReal (Real.exp (c * jt (cons x g) (n + 1))) =
        ENNReal.ofReal (Real.exp (c * x)) * ENNReal.ofReal (Real.exp (c * jt g n)) := by
      intro x g
      rw [jt_cons_succ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [hpt]
    have hq0 : 0 ≤ qq k c := le_max_of_le_left (div_nonneg (hk 0).le (by linarith [hc 0]))
    calc ∫⁻ x, ∫⁻ g, ENNReal.ofReal (Real.exp (c * x)) * ENNReal.ofReal (Real.exp (c * jt g n))
          ∂refMeasure k (i + 1) ∂expLaw (k i)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) *
            ∫⁻ g, ENNReal.ofReal (Real.exp (c * jt g n)) ∂refMeasure k (i + 1) ∂expLaw (k i) := by
          congr 1; funext x; rw [lintegral_const_mul _ (by fun_prop)]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) * ENNReal.ofReal (qq k c ^ n) ∂expLaw (k i) := by
          gcongr with x; exact lintegral_exp_jt hk hc0 hc n (i + 1)
      _ = ENNReal.ofReal (k i / (k i - c)) * ENNReal.ofReal (qq k c ^ n) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_mul_expLaw (hk i) (hc i)]
      _ ≤ ENNReal.ofReal (qq k c) * ENNReal.ofReal (qq k c ^ n) := by
          gcongr
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = ENNReal.ofReal (qq k c ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul hq0, pow_succ, mul_comm]

lemma qq_tendsto {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) : Tendsto (qq k) (𝓝 0) (𝓝 1) := by
  have h : ∀ j, Tendsto (fun c => k j / (k j - c)) (𝓝 0) (𝓝 1) := by
    intro j
    have h2 : Tendsto (fun c : ℝ => k j - c) (𝓝 0) (𝓝 (k j - 0)) :=
      (tendsto_const_nhds (x := k j)).sub tendsto_id
    have := (tendsto_const_nhds (x := k j)).div h2 (by simp [(hk j).ne'])
    simp only [sub_zero, div_self (hk j).ne'] at this
    exact this
  have := (h 0).max (h 1)
  simp only [max_self] at this
  exact this

section Super

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (k : Fin 2 → ℝ) (i : Fin 2)
  (N : ℕ) (θ c η0 : ℝ) (w : ℝ × ℝ)

/-- Block positions. -/
noncomputable def Zb (m : ℕ) (h : ℕ → ℝ) : ℝ × ℝ := zpos (nfl hα hβ) w i h (2 * N * m)

/-- Not yet exited by energy up to block `m`. -/
def Aset (m : ℕ) : Set (ℕ → ℝ) := {h | ∀ l ≤ m, lvG (α i) (β i) (Zb hα hβ i N w l h) ≤ η0}

/-- The Lyapunov function. -/
noncomputable def Vly (α β : Fin 2 → ℝ) (i : Fin 2) (θ : ℝ) (z : ℝ × ℝ) : ℝ := Real.exp (-(θ / 2) *
    Real.log (lvG (α i) (β i) z))

lemma Zb_succ (m : ℕ) (h : ℕ → ℝ) :
    Zb hα hβ i N w (m + 1) h = zpos (nfl hα hβ) (Zb hα hβ i N w m h) i (shiftSeq h (2 * N * m)) (2 *
        N) := by
  unfold Zb
  rw [show 2 * N * (m + 1) = 2 * N * m + 2 * N by ring, zpos_add,
    show 2 * N * m = 2 * (N * m) by ring, st_two_mul]

lemma jt_block (m : ℕ) (h : ℕ → ℝ) :
    jt h (2 * N * (m + 1)) = jt h (2 * N * m) + jt (shiftSeq h (2 * N * m)) (2 * N) := by
  rw [jt_shiftSeq, show 2 * N * m + 2 * N = 2 * N * (m + 1) by ring]; ring

lemma Zb_ne_zero (hw : w ≠ 0) (m : ℕ) (h : ℕ → ℝ) : Zb hα hβ i N w m h ≠ 0 := by
  intro h0
  have h1 := lvG_zpos_ge hα hβ w i h (2 * N * m)
  rw [show 2 * N * m = 2 * (N * m) by ring, st_two_mul] at h1
  have h2 : zpos (nfl hα hβ) w i h (2 * (N * m)) = 0 := by
    rw [show 2 * (N * m) = 2 * N * m by ring]; exact h0
  rw [h2] at h1
  have h3 := lvG_pos hα hβ i hw
  have h4 := pow_pos (mrat_pos hα hβ) (2 * (N * m))
  have h5 : lvG (α i) (β i) 0 = 0 := by simp [lvG, phi]
  rw [h5] at h1
  nlinarith

lemma Vly_succ (hw : w ≠ 0) (m : ℕ) (h : ℕ → ℝ) :
    Vly α β i θ (Zb hα hβ i N w (m + 1) h) =
      Vly α β i θ (Zb hα hβ i N w m h) * Fb α β hα hβ i N θ (Zb hα hβ i N w m h) (shiftSeq h (2 * N
          * m)) := by
  unfold Vly Fb
  rw [← Zb_succ, ← Real.exp_add]
  have h1 := lvG_pos hα hβ i (Zb_ne_zero hα hβ i N w hw (m + 1) h)
  have h2 := lvG_pos hα hβ i (Zb_ne_zero hα hβ i N w hw m h)
  rw [Real.log_div h1.ne' h2.ne']
  ring_nf

lemma Zb_dep (m : ℕ) {h h' : ℕ → ℝ} (hh : ∀ n < 2 * N * m, h n = h' n) :
    Zb hα hβ i N w m h = Zb hα hβ i N w m h' := zpos_dep _ w i hh

lemma Aset_dep (m : ℕ) {h h' : ℕ → ℝ} (hh : ∀ n < 2 * N * m, h n = h' n) :
    h ∈ Aset hα hβ i N η0 w m ↔ h' ∈ Aset hα hβ i N η0 w m := by
  simp only [Aset, Set.mem_ofPred_eq]
  have : ∀ l ≤ m, Zb hα hβ i N w l h = Zb hα hβ i N w l h' := fun l hl =>
    Zb_dep hα hβ i N w l (fun n hn => hh n (lt_of_lt_of_le hn (by nlinarith)))
  constructor
  · intro H l hl; rw [← this l hl]; exact H l hl
  · intro H l hl; rw [this l hl]; exact H l hl

lemma measurable_Zb (m : ℕ) : Measurable (Zb hα hβ i N w m) := measurable_zpos_nfl hα hβ w i _

lemma measurableSet_Aset (m : ℕ) : MeasurableSet (Aset hα hβ i N η0 w m) := by
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  simp only [Aset, Set.ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    measurableSet_le (hc.measurable.comp (measurable_Zb hα hβ i N w l)) measurable_const

end Super

section Super2

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (k : Fin 2 → ℝ) (i : Fin 2)
  (N : ℕ) (θ c η0 : ℝ) (w : ℝ × ℝ)

lemma measurable_zpos_nfl₂ (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => zpos (nfl hα hβ) p.1 i p.2 n := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hc : Continuous fun q : ℝ × (ℝ × ℝ) => nfl hα hβ (st i n) q.1 q.2 :=
      continuous_gflow (goodField_lv (hα (st i n)) (hβ (st i n)))
    have := hc.measurable.comp (((measurable_pi_apply n).comp measurable_snd).prodMk ih)
    exact this

lemma measurable_Fb₂ : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => Fb α β hα hβ i N θ p.1 p.2 := by
  unfold Fb
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  exact (measurable_const.mul (((hc.measurable.comp (measurable_zpos_nfl₂ hα hβ i (2 * N))).div
    (hc.measurable.comp measurable_fst)).log)).exp

/-- The supermartingale integrand. -/
noncomputable def Uint (m : ℕ) (h : ℕ → ℝ) : ℝ≥0∞ :=
  (Aset hα hβ i N η0 w m).indicator
    (fun h => ENNReal.ofReal (Vly α β i θ (Zb hα hβ i N w m h) * Real.exp (c * jt h (2 * N * m)))) h

lemma measurable_Uint (m : ℕ) : Measurable (Uint hα hβ i N θ c η0 w m) := by
  unfold Uint Vly
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  refine Measurable.indicator ?_ (measurableSet_Aset hα hβ i N η0 w m)
  exact ENNReal.measurable_ofReal.comp ((measurable_const.mul
    (hc.measurable.comp (measurable_Zb hα hβ i N w m)).log).exp.mul
    (measurable_const.mul (measurable_jt _)).exp)

/-- **Block supermartingale.** -/
theorem super_bound (hw : w ≠ 0) {ρ'' : ℝ} (hρ0 : 0 ≤ ρ'')
    (hinner : ∀ z : ℝ × ℝ, z ≠ 0 → lvG (α i) (β i) z ≤ η0 →
      ∫⁻ g, ENNReal.ofReal (Fb α β hα hβ i N θ z g * Real.exp (c * jt g (2 * N))) ∂refMeasure k i ≤
        ENNReal.ofReal ρ'') :
    ∀ m, ∫⁻ h, Uint hα hβ i N θ c η0 w m h ∂refMeasure k i ≤ ENNReal.ofReal (ρ'' ^ m * Vly α β i θ
        w) := by
  intro m
  induction m with
  | zero =>
    calc ∫⁻ h, Uint hα hβ i N θ c η0 w 0 h ∂refMeasure k i ≤ ∫⁻ _h, ENNReal.ofReal (Vly α β i θ w)
        ∂refMeasure k i := by
          apply lintegral_mono
          intro h
          unfold Uint
          have : Zb hα hβ i N w 0 h = w := by simp [Zb, zpos]
          by_cases hA : h ∈ Aset hα hβ i N η0 w 0
          · rw [Set.indicator_of_mem hA, this]; simp
          · rw [Set.indicator_of_notMem hA]; exact zero_le
      _ = _ := by simp
  | succ m ih =>
    set Gf : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞ := fun h g => Uint hα hβ i N θ c η0 w m h *
      ENNReal.ofReal (Fb α β hα hβ i N θ (Zb hα hβ i N w m h) g * Real.exp (c * jt g (2 * N)))
          with hGf
    have hle : ∀ h, Uint hα hβ i N θ c η0 w (m + 1) h ≤ Gf h (shiftSeq h (2 * N * m)) := by
      intro h
      simp only [hGf, Uint]
      by_cases hA : h ∈ Aset hα hβ i N η0 w (m + 1)
      · have hAm : h ∈ Aset hα hβ i N η0 w m := fun l hl => hA l (Nat.le_succ_of_le hl)
        rw [Set.indicator_of_mem hA, Set.indicator_of_mem hAm, Vly_succ hα hβ i N θ w hw m h,
          jt_block, ← ENNReal.ofReal_mul (by unfold Vly; positivity)]
        apply le_of_eq
        congr 1
        rw [mul_add, Real.exp_add]; ring
      · rw [Set.indicator_of_notMem hA]; exact zero_le
    have hGm : Measurable (Function.uncurry Gf) := by
      simp only [hGf]
      refine ((measurable_Uint hα hβ i N θ c η0 w m).comp measurable_fst).mul ?_
      refine ENNReal.measurable_ofReal.comp ?_
      exact ((measurable_Fb₂ hα hβ i N θ).comp ((measurable_Zb hα hβ i N w m).comp
          measurable_fst |>.prodMk
        measurable_snd)).mul (measurable_const.mul ((measurable_jt _).comp measurable_snd)).exp
    have hdep : ∀ h h' g, (∀ n < 2 * N * m, h n = h' n) → Gf h g = Gf h' g := by
      intro h h' g hh
      simp only [hGf, Uint]
      by_cases hA : h ∈ Aset hα hβ i N η0 w m
      · have hA' := (Aset_dep hα hβ i N η0 w m hh).1 hA
        rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA', Zb_dep hα hβ i N w m hh, jt_dep hh]
      · have hA' : h' ∉ Aset hα hβ i N η0 w m := fun h' => hA ((Aset_dep hα hβ i N η0 w m hh).2 h')
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA', zero_mul, zero_mul]
    have hst : st i (2 * N * m) = i := by rw [show 2 * N * m = 2 * (N * m) by ring, st_two_mul]
    calc ∫⁻ h, Uint hα hβ i N θ c η0 w (m + 1) h ∂refMeasure k i
        ≤ ∫⁻ h, Gf h (shiftSeq h (2 * N * m)) ∂refMeasure k i := lintegral_mono hle
      _ = ∫⁻ h, ∫⁻ g, Gf h g ∂refMeasure k (st i (2 * N * m)) ∂refMeasure k i :=
          lintegral_shift k (2 * N * m) i Gf hGm hdep
      _ ≤ ∫⁻ h, Uint hα hβ i N θ c η0 w m h * ENNReal.ofReal ρ'' ∂refMeasure k i := by
          rw [hst]
          apply lintegral_mono
          intro h
          simp only [hGf]
          have hfin : Uint hα hβ i N θ c η0 w m h ≠ ⊤ := by
            unfold Uint
            by_cases hA : h ∈ Aset hα hβ i N η0 w m
            · rw [Set.indicator_of_mem hA]; exact ENNReal.ofReal_ne_top
            · rw [Set.indicator_of_notMem hA]; exact ENNReal.zero_ne_top
          rw [lintegral_const_mul' _ _ hfin]
          by_cases hA : h ∈ Aset hα hβ i N η0 w m
          · gcongr
            exact hinner _ (Zb_ne_zero hα hβ i N w hw m h) (hA m le_rfl)
          · simp [Uint, Set.indicator_of_notMem hA]
      _ = (∫⁻ h, Uint hα hβ i N θ c η0 w m h ∂refMeasure k i) * ENNReal.ofReal ρ'' :=
          lintegral_mul_const _ (measurable_Uint hα hβ i N θ c η0 w m)
      _ ≤ ENNReal.ofReal (ρ'' ^ m * Vly α β i θ w) * ENNReal.ofReal ρ'' := by gcongr
      _ = ENNReal.ofReal (ρ'' ^ (m + 1) * Vly α β i θ w) := by
          rw [← ENNReal.ofReal_mul (by unfold Vly; positivity)]; congr 1; ring

end Super2

end P1E

section P1X

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
section Inner

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {k : Fin 2 → ℝ}

/-- Time weights barely change the contraction. -/
theorem inner_bound (hk : ∀ j, 0 < k j) (i : Fin 2) (N : ℕ) {θ ρ' : ℝ} (hθ : 0 < θ) (hρ' : ρ' < 1)
    {δ : ℝ} (hcon : ∀ w : ℝ × ℝ, w ≠ 0 → ‖w‖ ≤ δ → ∫ h, Fb α β hα hβ i N θ w h ∂refMeasure k i ≤
        ρ') :
    ∃ c : ℝ, 0 < c ∧ (∀ j, c < k j) ∧ ∀ z : ℝ × ℝ, z ≠ 0 → ‖z‖ ≤ δ →
      ∫⁻ g, ENNReal.ofReal (Fb α β hα hβ i N θ z g * Real.exp (c * jt g (2 * N))) ∂refMeasure k i ≤
        ENNReal.ofReal ((1 + ρ') / 2) := by
  set Bd := Real.exp (-(θ / 2) * ((2 * N : ℕ) * Real.log (mrat α β)))
  have hBd : 0 < Bd := Real.exp_pos _
  -- choose `c`
  have hlim : Tendsto (fun c => Bd * (qq k c ^ (2 * N) - 1)) (𝓝 0) (𝓝 0) := by
    have := ((qq_tendsto hk).pow (2 * N)).sub_const 1
    simpa using this.const_mul Bd
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), Bd * (qq k c ^ (2 * N) - 1) < (1 - ρ') / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), Bd * (qq k c ^ (2 * N) - 1) < (1 - ρ') / 2 ∧ c < min (k 0) (k 1)
      ∧ 0 < c := by
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds (gt_mem_nhds (lt_min (hk 0) (hk 1))),
      self_mem_nhdsWithin] with c h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨c, hc1, hc2, hc0⟩ := hev2.exists
  have hck : ∀ j, c < k j := by
    intro j; fin_cases j
    · exact hc2.trans_le (min_le_left _ _)
    · exact hc2.trans_le (min_le_right _ _)
  refine ⟨c, hc0, hck, fun z hz hzδ => ?_⟩
  have hFbint : Integrable (Fb α β hα hβ i N θ z) (refMeasure k i) :=
    integrable_of_abs_le (measurable_Fb hα hβ i N θ z) (fun h => by
      rw [abs_of_nonneg (Fb_nonneg hα hβ i N θ z h)]; exact Fb_le (i := i) (N := N) hα hβ hθ hz h)
  have hpt : ∀ᵐ g ∂refMeasure k i, ENNReal.ofReal (Fb α β hα hβ i N θ z g * Real.exp (c * jt g (2 *
      N))) ≤
      ENNReal.ofReal (Fb α β hα hβ i N θ z g) + ENNReal.ofReal Bd * ENNReal.ofReal (Real.exp (c * jt
          g (2 * N)) - 1) := by
    filter_upwards [ae_good hk i] with g hg
    have hjt := jt_nonneg hg (2 * N)
    have he : 1 ≤ Real.exp (c * jt g (2 * N)) := Real.one_le_exp (mul_nonneg hc0.le hjt)
    have hF := Fb_le (i := i) (N := N) hα hβ hθ hz g
    have hF0 := Fb_nonneg hα hβ i N θ z g
    rw [← ENNReal.ofReal_mul hBd.le, ← ENNReal.ofReal_add hF0 (mul_nonneg hBd.le (by linarith))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hE : ∫⁻ g, ENNReal.ofReal (Real.exp (c * jt g (2 * N)) - 1) ∂refMeasure k i ≤
      ENNReal.ofReal (qq k c ^ (2 * N) - 1) := by
    have h1 := lintegral_exp_jt hk hc0.le hck (2 * N) i
    have hsplit : ∀ᵐ g ∂refMeasure k i, ENNReal.ofReal (Real.exp (c * jt g (2 * N))) =
        ENNReal.ofReal (Real.exp (c * jt g (2 * N)) - 1) + 1 := by
      filter_upwards [ae_good hk i] with g hg
      have he : 1 ≤ Real.exp (c * jt g (2 * N)) := Real.one_le_exp (mul_nonneg hc0.le (jt_nonneg hg
          _))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]; congr 1; ring
    rw [lintegral_congr_ae hsplit, lintegral_add_right _ measurable_const] at h1
    simp only [lintegral_const, measure_univ, mul_one] at h1
    have hq1 : 1 ≤ qq k c ^ (2 * N) := by
      apply one_le_pow₀
      unfold qq
      apply le_max_of_le_left
      rw [le_div_iff₀ (by linarith [hck 0])]; linarith
    have : ENNReal.ofReal (qq k c ^ (2 * N)) = ENNReal.ofReal (qq k c ^ (2 * N) - 1) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]; congr 1; ring
    rw [this] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h1
  calc ∫⁻ g, ENNReal.ofReal (Fb α β hα hβ i N θ z g * Real.exp (c * jt g (2 * N))) ∂refMeasure k i
      ≤ ∫⁻ g, (ENNReal.ofReal (Fb α β hα hβ i N θ z g) +
          ENNReal.ofReal Bd * ENNReal.ofReal (Real.exp (c * jt g (2 * N)) - 1)) ∂refMeasure k i :=
        lintegral_mono_ae hpt
    _ = ∫⁻ g, ENNReal.ofReal (Fb α β hα hβ i N θ z g) ∂refMeasure k i +
          ENNReal.ofReal Bd * ∫⁻ g, ENNReal.ofReal (Real.exp (c * jt g (2 * N)) - 1) ∂refMeasure k
              i := by
        have hm1 : Measurable fun g => ENNReal.ofReal (Fb α β hα hβ i N θ z g) :=
          ENNReal.measurable_ofReal.comp (measurable_Fb hα hβ i N θ z)
        have hm2 : Measurable fun g : ℕ → ℝ => ENNReal.ofReal (Real.exp (c * jt g (2 * N)) - 1) :=
          ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_jt _)).exp.sub_const 1)
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
    _ ≤ ENNReal.ofReal ρ' + ENNReal.ofReal Bd * ENNReal.ofReal (qq k c ^ (2 * N) - 1) := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal hFbint
          (Filter.Eventually.of_forall fun h => Fb_nonneg hα hβ i N θ z h)]
        exact ENNReal.ofReal_le_ofReal (hcon z hz hzδ)
    _ ≤ ENNReal.ofReal ((1 + ρ') / 2) := by
        rw [← ENNReal.ofReal_mul hBd.le]
        have hρ0 : 0 ≤ ρ' := (integral_nonneg (fun h => Fb_nonneg hα hβ i N θ z h)).trans (hcon z hz
            hzδ)
        rw [← ENNReal.ofReal_add hρ0 (mul_nonneg hBd.le (by
          have hq1 : 1 ≤ qq k c ^ (2 * N) := by
            apply one_le_pow₀; unfold qq; apply le_max_of_le_left
            rw [le_div_iff₀ (by linarith [hck 0])]; linarith
          linarith))]
        apply ENNReal.ofReal_le_ofReal
        linarith

end Inner

section Gbound

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (k : Fin 2 → ℝ) (i : Fin 2)
  (N : ℕ) (θ c η0 : ℝ) (w : ℝ × ℝ)

/-- Measurable upper bound for `η ^ τ`. -/
noncomputable def gbound (h : ℕ → ℝ) : ℝ≥0∞ :=
  (Aset hα hβ i N η0 w 0)ᶜ.indicator 1 h +
    ∑' m, (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
      (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h +
    (⋂ m, Aset hα hβ i N η0 w m).indicator (fun _ => ⊤) h

lemma one_le_Vly_on_Aset (hw : w ≠ 0) (_hη0 : 0 < η0) {m : ℕ} {h : ℕ → ℝ}
    (hA : h ∈ Aset hα hβ i N η0 w m) (hθ : 0 < θ) :
    1 ≤ Real.exp ((θ / 2) * Real.log η0) * Vly α β i θ (Zb hα hβ i N w m h) := by
  unfold Vly
  rw [← Real.exp_add]
  apply Real.one_le_exp
  have hG := lvG_pos hα hβ i (Zb_ne_zero hα hβ i N w hw m h)
  have hle := Real.log_le_log hG (hA m le_rfl)
  nlinarith

theorem lintegral_gbound (hk : ∀ j, 0 < k j) (hw : w ≠ 0) (hη0 : 0 < η0) (hθ : 0 < θ) (hc0 : 0 ≤ c)
    (hck : ∀ j, c < k j) {ρ'' : ℝ} (hρ0 : 0 ≤ ρ'') (hρ1 : ρ'' < 1)
    (hsup : ∀ m, ∫⁻ h, Uint hα hβ i N θ c η0 w m h ∂refMeasure k i ≤ ENNReal.ofReal (ρ'' ^ m * Vly α
        β i θ w)) :
    ∫⁻ h, gbound hα hβ i N c η0 w h ∂refMeasure k i ≤
      1 + ENNReal.ofReal (Real.exp ((θ / 2) * Real.log η0) * qq k c ^ (2 * N) * Vly α β i θ w) *
        (1 - ENNReal.ofReal ρ'')⁻¹ := by
  set E0 := Real.exp ((θ / 2) * Real.log η0)
  have hE0 : 0 < E0 := Real.exp_pos _
  have hq0 : 0 ≤ qq k c := le_max_of_le_left (div_nonneg (hk 0).le (by linarith [hck 0]))
  have hV0 : 0 ≤ Vly α β i θ w := (Real.exp_pos _).le
  have hmA := measurableSet_Aset hα hβ i N η0 w
  -- term (a)
  have ha : ∫⁻ h, (Aset hα hβ i N η0 w 0)ᶜ.indicator 1 h ∂refMeasure k i ≤ 1 := by
    rw [lintegral_indicator_one (hmA 0).compl]; exact prob_le_one
  -- term (b)
  have hb : ∀ m, ∫⁻ h, (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
      (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h ∂refMeasure k i ≤
      ENNReal.ofReal (E0 * qq k c ^ (2 * N) * Vly α β i θ w) * ENNReal.ofReal ρ'' ^ m := by
    intro m
    set G : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞ := fun h g =>
      ENNReal.ofReal E0 * Uint hα hβ i N θ c η0 w m h * ENNReal.ofReal (Real.exp (c * jt g (2 * N)))
          with hG
    have hpt : ∀ h, (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
        (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h ≤ G h (shiftSeq h (2 * N
            * m)) := by
      intro h
      by_cases hh : h ∈ Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)
      · rw [Set.indicator_of_mem hh]
        simp only [hG, Uint, Set.indicator_of_mem hh.1]
        rw [← ENNReal.ofReal_mul hE0.le, ← ENNReal.ofReal_mul (by unfold Vly; positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [jt_block, mul_add, Real.exp_add]
        have h1 := one_le_Vly_on_Aset hα hβ i N θ η0 w hw hη0 hh.1 hθ
        have h2 := Real.exp_pos (c * jt h (2 * N * m))
        have h3 := Real.exp_pos (c * jt (shiftSeq h (2 * N * m)) (2 * N))
        nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos h2 h3).le]
      · rw [Set.indicator_of_notMem hh]; exact zero_le
    have hGm : Measurable (Function.uncurry G) :=
      ((measurable_const.mul ((measurable_Uint hα hβ i N θ c η0 w m).comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp ((measurable_const.mul ((measurable_jt _).comp
            measurable_snd)).exp))
    have hdep : ∀ h h' g, (∀ n < 2 * N * m, h n = h' n) → G h g = G h' g := by
      intro h h' g hh
      simp only [hG, Uint]
      by_cases hA : h ∈ Aset hα hβ i N η0 w m
      · have hA' := (Aset_dep hα hβ i N η0 w m hh).1 hA
        rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA', Zb_dep hα hβ i N w m hh, jt_dep hh]
      · have hA' : h' ∉ Aset hα hβ i N η0 w m := fun h' => hA ((Aset_dep hα hβ i N η0 w m hh).2 h')
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA']
    have hst : st i (2 * N * m) = i := by rw [show 2 * N * m = 2 * (N * m) by ring, st_two_mul]
    calc _ ≤ ∫⁻ h, G h (shiftSeq h (2 * N * m)) ∂refMeasure k i := lintegral_mono hpt
      _ = ∫⁻ h, ∫⁻ g, G h g ∂refMeasure k (st i (2 * N * m)) ∂refMeasure k i :=
          lintegral_shift k (2 * N * m) i G hGm hdep
      _ = ∫⁻ h, ENNReal.ofReal E0 * Uint hα hβ i N θ c η0 w m h *
            ∫⁻ g, ENNReal.ofReal (Real.exp (c * jt g (2 * N))) ∂refMeasure k i ∂refMeasure k i := by
          rw [hst]
          congr 1; funext h
          simp only [hG]
          have hm : Measurable fun g : ℕ → ℝ => ENNReal.ofReal (Real.exp (c * jt g (2 * N))) :=
            ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_jt _)).exp)
          rw [lintegral_const_mul _ hm]
      _ ≤ ∫⁻ h, ENNReal.ofReal E0 * Uint hα hβ i N θ c η0 w m h * ENNReal.ofReal (qq k c ^ (2 * N))
            ∂refMeasure k i := by
          gcongr with h; exact lintegral_exp_jt hk hc0 hck (2 * N) i
      _ = ENNReal.ofReal E0 * (∫⁻ h, Uint hα hβ i N θ c η0 w m h ∂refMeasure k i) *
            ENNReal.ofReal (qq k c ^ (2 * N)) := by
          have hm : Measurable fun h => ENNReal.ofReal E0 * Uint hα hβ i N θ c η0 w m h :=
            measurable_const.mul (measurable_Uint hα hβ i N θ c η0 w m)
          rw [lintegral_mul_const _ hm, lintegral_const_mul _ (measurable_Uint hα hβ i N θ c η0 w
              m)]
      _ ≤ ENNReal.ofReal E0 * ENNReal.ofReal (ρ'' ^ m * Vly α β i θ w) * ENNReal.ofReal (qq k c ^ (2
          * N)) := by
          gcongr; exact hsup m
      _ = ENNReal.ofReal (E0 * qq k c ^ (2 * N) * Vly α β i θ w) * ENNReal.ofReal ρ'' ^ m := by
          rw [← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_mul hE0.le, ← ENNReal.ofReal_mul
              (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- term (c)
  have hc : (refMeasure k i) (⋂ m, Aset hα hβ i N η0 w m) = 0 := by
    have hle : ∀ m, (refMeasure k i) (⋂ m, Aset hα hβ i N η0 w m) ≤
        ENNReal.ofReal (E0 * Vly α β i θ w * ρ'' ^ m) := by
      intro m
      calc (refMeasure k i) (⋂ m, Aset hα hβ i N η0 w m) ≤ (refMeasure k i) (Aset hα hβ i N η0 w
          m) :=
            measure_mono (Set.iInter_subset _ m)
        _ = ∫⁻ h, (Aset hα hβ i N η0 w m).indicator 1 h ∂refMeasure k i :=
            (lintegral_indicator_one (hmA m)).symm
        _ ≤ ∫⁻ h, ENNReal.ofReal E0 * Uint hα hβ i N θ c η0 w m h ∂refMeasure k i := by
            apply lintegral_mono_ae
            filter_upwards [ae_good hk i] with h hg
            by_cases hA : h ∈ Aset hα hβ i N η0 w m
            · rw [Set.indicator_of_mem hA]
              simp only [Uint, Set.indicator_of_mem hA, Pi.one_apply]
              rw [← ENNReal.ofReal_mul hE0.le, ← ENNReal.ofReal_one]
              apply ENNReal.ofReal_le_ofReal
              have h1 := one_le_Vly_on_Aset hα hβ i N θ η0 w hw hη0 hA hθ
              have h2 : 1 ≤ Real.exp (c * jt h (2 * N * m)) :=
                Real.one_le_exp (mul_nonneg hc0 (jt_nonneg hg _))
              have hV := (Real.exp_pos (-(θ / 2) * Real.log (lvG (α i) (β i) (Zb hα hβ i N w m
                  h)))).le
              calc (1 : ℝ) ≤ E0 * Vly α β i θ (Zb hα hβ i N w m h) := h1
                _ ≤ E0 * (Vly α β i θ (Zb hα hβ i N w m h) * Real.exp (c * jt h (2 * N * m))) := by
                    gcongr
                    have : 0 ≤ Vly α β i θ (Zb hα hβ i N w m h) := by unfold Vly; positivity
                    nlinarith
            · rw [Set.indicator_of_notMem hA]; exact zero_le
        _ = ENNReal.ofReal E0 * ∫⁻ h, Uint hα hβ i N θ c η0 w m h ∂refMeasure k i :=
            lintegral_const_mul _ (measurable_Uint hα hβ i N θ c η0 w m)
        _ ≤ ENNReal.ofReal E0 * ENNReal.ofReal (ρ'' ^ m * Vly α β i θ w) := by gcongr; exact hsup m
        _ = ENNReal.ofReal (E0 * Vly α β i θ w * ρ'' ^ m) := by
            rw [← ENNReal.ofReal_mul hE0.le]; congr 1; ring
    have ht : Tendsto (fun m => ENNReal.ofReal (E0 * Vly α β i θ w * ρ'' ^ m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (E0 * Vly α β i θ w)
    exact le_antisymm (ge_of_tendsto' ht hle) zero_le
  -- combine
  have hmb : ∀ m, Measurable ((Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
      (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1)))))) := fun m =>
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_jt _)).exp)).indicator
      ((hmA m).diff (hmA (m + 1)))
  unfold gbound
  rw [lintegral_add_left (by
      exact (measurable_one.indicator (hmA 0).compl).add (Measurable.tsum hmb)),
    lintegral_add_left (measurable_one.indicator (hmA 0).compl),
    lintegral_tsum (fun m => (hmb m).aemeasurable),
    lintegral_indicator (MeasurableSet.iInter hmA), setLIntegral_const, hc, mul_zero, add_zero]
  calc ∫⁻ h, (Aset hα hβ i N η0 w 0)ᶜ.indicator 1 h ∂refMeasure k i + ∑' m, ∫⁻ h,
        (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
          (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h ∂refMeasure k i
      ≤ 1 + ∑' m, ENNReal.ofReal (E0 * qq k c ^ (2 * N) * Vly α β i θ w) * ENNReal.ofReal ρ'' ^ m :=
          by
        gcongr with m; exact hb m
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end Gbound

section ExitPt

lemma swPath_jt {E : Type*} {fl : Fin 2 → ℝ → E → E} (hfl : ∀ j z, fl j 0 z = z) {w : E} {i : Fin 2}
    {h : ℕ → ℝ} (hg : h ∈ Good) (n : ℕ) : swPath fl w i h (jt h n) = zpos fl w i h n := by
  have hc : cnt h (jt h n) = n := (cnt_eq_iff hg (jt_nonneg hg n) n).2 ⟨le_rfl, (jt_strictMono hg)
      (Nat.lt_succ_self n)⟩
  simp only [swPath, hc, sub_self, hfl]

lemma sInf_le_of_far {P : ℝ → Prop} {t : ℝ} (ht : 0 ≤ t) (hP : P t) :
    sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) = r ∧ P s} ≤ (t.toNNReal : ℝ≥0∞) :=
  sInf_le ⟨t, ht, rfl, hP⟩

/-- Exit time of a path from the set where `far` fails. -/
noncomputable def rexit (far : ℝ × ℝ → Prop) (P : ℝ → ℝ × ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) = r ∧ far (P s)}

/-- `exp (c r)` with `⊤ ↦ ⊤`. -/
noncomputable def epow (c : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ := if r = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (c
    * r.toReal))

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (i : Fin 2) (N : ℕ) (c η0 : ℝ)
  (w : ℝ × ℝ)

/-- **Pointwise exit bound.** -/
theorem exit_le_gbound (hc0 : 0 ≤ c) {far : ℝ × ℝ → Prop} (hfar : ∀ z, η0 < lvG (α i) (β i) z → far
    z)
    {h : ℕ → ℝ} (hg : h ∈ Good) :
    epow c (rexit far (swPath (nfl hα hβ) w i h)) ≤ gbound hα hβ i N c η0 w h := by
  set r := rexit far (swPath (nfl hα hβ) w i h) with hrdef
  unfold epow
  have hfl : ∀ j z, nfl hα hβ j 0 z = z := fun j z => gflow_zero _ z
  unfold gbound
  by_cases hA0 : h ∈ Aset hα hβ i N η0 w 0
  · by_cases hall : h ∈ ⋂ m, Aset hα hβ i N η0 w m
    · rw [Set.indicator_of_mem hall]; simp
    · simp only [Set.mem_iInter, not_forall] at hall
      have hex : ∃ m, h ∉ Aset hα hβ i N η0 w (m + 1) := by
        obtain ⟨m, hm⟩ := hall
        cases m with
        | zero => exact absurd hA0 hm
        | succ m => exact ⟨m, hm⟩
      classical
      set m := Nat.find hex with hmdef
      have hm1 : h ∉ Aset hα hβ i N η0 w (m + 1) := Nat.find_spec hex
      have hm0 : h ∈ Aset hα hβ i N η0 w m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0]; exact hA0
        · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          have := Nat.find_min hex (show m' < m by omega)
          rw [hm']; push Not at this; exact this
      have hfarZ : η0 < lvG (α i) (β i) (Zb hα hβ i N w (m + 1) h) := by
        by_contra hcon
        push Not at hcon
        apply hm1
        intro l hl
        rcases Nat.lt_or_ge l (m + 1) with hl' | hl'
        · exact hm0 l (by omega)
        · rw [show l = m + 1 by omega]; exact hcon
      set T := jt h (2 * N * (m + 1))
      have hT : 0 ≤ T := jt_nonneg hg _
      have hfarT : far (swPath (nfl hα hβ) w i h T) := by
        rw [swPath_jt hfl hg]; exact hfar _ hfarZ
      have hr : r ≤ (T.toNNReal : ℝ≥0∞) := sInf_le_of_far hT hfarT
      have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hr
      have hrT : r.toReal ≤ T := by
        have := ENNReal.toReal_mono ENNReal.coe_ne_top hr
        simpa [Real.coe_toNNReal _ hT] using this
      simp only [hrtop, ite_false]
      have hmem : h ∈ Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1) := ⟨hm0, hm1⟩
      calc ENNReal.ofReal (Real.exp (c * r.toReal)) ≤ ENNReal.ofReal (Real.exp (c * T)) := by
            apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.2; nlinarith
        _ = (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
              (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h := by
            rw [Set.indicator_of_mem hmem]
        _ ≤ ∑' m, (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
              (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h :=
            le_tsum (fun m => (Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
              (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1))))) h) m
        _ ≤ _ := by
            refine le_trans ?_ (le_add_of_nonneg_right zero_le)
            exact le_add_of_nonneg_left zero_le
  · have hfar0 : far (swPath (nfl hα hβ) w i h 0) := by
      have := swPath_jt hfl hg (w := w) (i := i) 0
      rw [jt_zero] at this
      rw [this]
      apply hfar
      simp only [Aset, Set.mem_ofPred_eq, not_forall] at hA0
      obtain ⟨l, hl, hlt⟩ := hA0
      rw [show l = 0 by omega] at hlt
      simpa [Zb, zpos] using not_le.1 hlt
    have hr : r ≤ ((0 : ℝ).toNNReal : ℝ≥0∞) := sInf_le_of_far le_rfl hfar0
    have hr0 : r = 0 := by simpa using hr
    rw [hr0, Set.indicator_of_mem (show h ∈ (Aset hα hβ i N η0 w 0)ᶜ from hA0)]
    simp only [ENNReal.zero_ne_top, ite_false, ENNReal.toReal_zero, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, Pi.one_apply]
    rw [add_assoc]
    exact le_add_of_nonneg_right zero_le

end ExitPt

end P1X

section P1F

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
section RefPart1

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {k : Fin 2 → ℝ}

lemma measurable_gbound (i : Fin 2) (N : ℕ) (c η0 : ℝ) (w : ℝ × ℝ) :
    Measurable (gbound hα hβ i N c η0 w) := by
  have hmA := measurableSet_Aset hα hβ i N η0 w
  have hmb : ∀ m, Measurable ((Aset hα hβ i N η0 w m \ Aset hα hβ i N η0 w (m + 1)).indicator
      (fun h => ENNReal.ofReal (Real.exp (c * jt h (2 * N * (m + 1)))))) := fun m =>
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_jt _)).exp)).indicator
      ((hmA m).diff (hmA (m + 1)))
  unfold gbound
  exact ((measurable_one.indicator (hmA 0).compl).add (Measurable.tsum hmb)).add
    (measurable_const.indicator (MeasurableSet.iInter hmA))

/-- Energy level below which the block contraction applies. -/
noncomputable def eta0 (a b δ : ℝ) : ℝ := min a b * min (phi0 / 2) (δ ^ 2 / 3)

lemma eta0_pos {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) : 0 < eta0 a b δ := by
  unfold eta0; have := phi0_pos; have := lt_min ha hb; positivity

lemma norm_le_of_lvG_le_eta0 {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : lvG a b z ≤ eta0 a b δ) : ‖z‖ ≤ δ := by
  have hm := lt_min ha hb
  have hp := phi0_pos
  have h1 : lvG a b z < min a b * phi0 := by
    calc lvG a b z ≤ eta0 a b δ := hz
      _ ≤ min a b * (phi0 / 2) := by unfold eta0; gcongr; exact min_le_left _ _
      _ < min a b * phi0 := by nlinarith
  have h2 := norm_lt_half_of_lvG ha hb h1
  have h3 := lvG_ge ha hb h2.le
  have h4 : eta0 a b δ ≤ min a b * (δ ^ 2 / 3) := by unfold eta0; gcongr; exact min_le_right _ _
  have h5 : ‖z‖ ^ 2 ≤ δ ^ 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg z]

/-- **Part 1 in the reference model** for a fixed starting state. -/
theorem part1_ref (hk : ∀ j, 0 < k j) (i : Fin 2) (hs1 : sR α β i ≠ 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ c η0 θ K : ℝ, 0 < c ∧ 0 < η0 ∧ 0 < θ ∧ 0 ≤ K ∧ ∀ w : ℝ × ℝ, w ≠ 0 →
      ∫⁻ h, gbound hα hβ i N c η0 w h ∂refMeasure k i ≤
        1 + ENNReal.ofReal (K * Vly α β i θ w) := by
  obtain ⟨N, θ, δ, ρ', hθ, hδ, hρ', hcon⟩ := nl_contract hα hβ hk i hs1
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hw : ((δ, 0) : ℝ × ℝ) ≠ 0 := by
        intro h; have := congrArg Prod.fst h; simp at this; linarith
      have hn : ‖((δ, 0) : ℝ × ℝ)‖ ≤ δ := by
        rw [norm_prod_eq]; simp [abs_of_pos hδ, hδ.le]
      have h1 := hcon _ hw hn
      have hG := lvG_pos hα hβ i hw
      have hF : ∀ h, Fb α β hα hβ i N θ ((δ, 0) : ℝ × ℝ) h = 1 := by
        intro h
        subst h0
        simp only [Fb, zpos, div_self hG.ne', Real.log_one, mul_zero, Real.exp_zero]
      simp only [hF, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
      linarith
    · exact h0
  obtain ⟨c, hc0, hck, hinner⟩ := inner_bound hα hβ hk i N hθ hρ' hcon
  set η0 := eta0 (α i) (β i) δ
  have hη0 := eta0_pos (hα i) (hβ i) hδ
  set ρ'' := max ((1 + ρ') / 2) 0 with hρ''def
  have hρ''1 : ρ'' < 1 := max_lt (by linarith) one_pos
  have hρ''0 : 0 ≤ ρ'' := le_max_right _ _
  set E0 := Real.exp ((θ / 2) * Real.log η0)
  have hq0 : 0 ≤ qq k c := le_max_of_le_left (div_nonneg (hk 0).le (by linarith [hck 0]))
  refine ⟨N, hN, c, η0, θ, E0 * qq k c ^ (2 * N) / (1 - ρ''), hc0, hη0, hθ,
    div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0 _)) (by linarith), fun w hw => ?_⟩
  have hinner' : ∀ z : ℝ × ℝ, z ≠ 0 → lvG (α i) (β i) z ≤ η0 →
      ∫⁻ g, ENNReal.ofReal (Fb α β hα hβ i N θ z g * Real.exp (c * jt g (2 * N))) ∂refMeasure k i ≤
        ENNReal.ofReal ρ'' := fun z hz hzη =>
    (hinner z hz (norm_le_of_lvG_le_eta0 (hα i) (hβ i) hδ hzη)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsup := super_bound hα hβ k i N θ c η0 w hw hρ''0 hinner'
  have hgb := lintegral_gbound hα hβ k i N θ c η0 w hk hw hη0 hθ hc0.le hck hρ''0 hρ''1 hsup
  refine hgb.trans (le_of_eq ?_)
  congr 1
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal ρ'' = ENNReal.ofReal (1 - ρ'') := by
    rw [ENNReal.ofReal_sub _ hρ''0, ENNReal.ofReal_one]
  rw [h1, ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by
    have : 0 ≤ Vly α β i θ w := (Real.exp_pos _).le
    have := (Real.exp_pos ((θ / 2) * Real.log η0)).le
    positivity)]
  congr 1
  ring

end RefPart1

end P1F

section P1G

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
open WantedExt.Biology.SwitchingLotkaVolterraWanted
variable (p : Params)

/-! # Part 1 for the given process: geometry of the constants -/

lemma sR_ne_one_of_noncoll
    (hnoncoll : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
      (p.field 0 z).1 * (p.field 1 z).2 - (p.field 0 z).2 * (p.field 1 z).1 ≠ 0) (i : Fin 2) :
    sR (lα p) (lβ p) i ≠ 1 := by
  obtain ⟨z, hz1, hz2, hdet⟩ := hnoncoll
  have hbd : p.b 0 * p.d 1 ≠ p.d 0 * p.b 1 := by
    intro h
    apply hdet
    simp only [Params.field]
    rw [a_eq p 0, a_eq p 1, c_eq p 0, c_eq p 1]
    linear_combination (z.1 * z.2 * (eQ p - z.2) * (z.1 - eP p)) * h
  intro hs
  have hP := eP_pos p
  have hQ := eQ_pos p
  have ha := fun j => lα_pos p j
  have hb := fun j => lβ_pos p j
  unfold sR at hs
  rw [div_eq_one_iff_eq
      (by have := Real.sqrt_pos.2 (hb i); have := Real.sqrt_pos.2 (ha (i + 1)); positivity),
    ← Real.sqrt_mul (ha i).le, ← Real.sqrt_mul (hb i).le] at hs
  have hs2 := Real.sqrt_inj (mul_pos (ha i) (hb (i + 1))).le (mul_pos (hb i) (ha (i + 1))).le |>.1
      hs
  simp only [lα, lβ] at hs2
  apply hbd
  have hPQ : eP p * eQ p ≠ 0 := by positivity
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [show (0 : Fin 2) + 1 = 1 from rfl] at hs2
    have : (p.b 0 * p.d 1) * (eP p * eQ p) = (p.d 0 * p.b 1) * (eP p * eQ p) :=
        by linear_combination hs2
    exact mul_right_cancel₀ hPQ this
  · simp only [show (1 : Fin 2) + 1 = 0 from rfl] at hs2
    have : (p.b 0 * p.d 1) * (eP p * eQ p) = (p.d 0 * p.b 1) * (eP p * eQ p) :=
        by linear_combination -hs2
    exact mul_right_cancel₀ hPQ this

lemma abs_exp_sub_one_ge (s : ℝ) : 1 - Real.exp (-|s|) ≤ |Real.exp s - 1| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp s])]
    have h1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h2 := Real.add_one_le_exp s
    have h3 := Real.add_one_le_exp (-s)
    nlinarith [Real.exp_pos s, Real.exp_pos (-s)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h]), neg_neg]
    linarith

/-- Exit distance in original coordinates. -/
noncomputable def epsOf (r : ℝ) : ℝ := min (eP p) (eQ p) * (1 - Real.exp (-r))

lemma epsOf_pos {r : ℝ} (hr : 0 < r) : 0 < epsOf p r := by
  unfold epsOf
  have := lt_min (eP_pos p) (eQ_pos p)
  have : Real.exp (-r) < 1 := (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  have := (Real.exp_pos (-r))
  nlinarith

lemma dist_ge_of_norm_ge {r : ℝ} (hr : 0 ≤ r) {z : ℝ × ℝ} (hz : r ≤ ‖z‖) :
    epsOf p r ≤ Params.euclidDist (expc p z) p.equilibrium := by
  rw [norm_prod_eq] at hz
  have hP := eP_pos p
  have hQ := eQ_pos p
  have hm1 := min_le_left (eP p) (eQ p)
  have hm2 := min_le_right (eP p) (eQ p)
  have hmpos := lt_min hP hQ
  unfold Params.euclidDist epsOf
  simp only [expc, equilibrium_eq]
  have hmono : ∀ s, r ≤ |s| → 1 - Real.exp (-r) ≤ |Real.exp s - 1| := by
    intro s hs
    have h1 : Real.exp (-|s|) ≤ Real.exp (-r) := Real.exp_le_exp.2 (by linarith)
    have h2 := abs_exp_sub_one_ge s
    linarith
  have he : 0 ≤ 1 - Real.exp (-r) := by
    have := Real.exp_le_one_iff.2 (show -r ≤ 0 by linarith); linarith
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h] at hz
    have h1 := hmono z.2 hz
    have h2 : min (eP p) (eQ p) * (1 - Real.exp (-r)) ≤ |eQ p * Real.exp z.2 - eQ p| := by
      rw [show eQ p * Real.exp z.2 - eQ p = eQ p * (Real.exp z.2 - 1)
          by ring, abs_mul, abs_of_pos hQ]
      exact mul_le_mul hm2 h1 he hQ.le
    calc _ ≤ |eQ p * Real.exp z.2 - eQ p| := h2
      _ = Real.sqrt ((eQ p * Real.exp z.2 - eQ p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (eP p * Real.exp z.1 - eP p)])
  · rw [max_eq_left h] at hz
    have h1 := hmono z.1 hz
    have h2 : min (eP p) (eQ p) * (1 - Real.exp (-r)) ≤ |eP p * Real.exp z.1 - eP p| := by
      rw [show eP p * Real.exp z.1 - eP p = eP p * (Real.exp z.1 - 1)
          by ring, abs_mul, abs_of_pos hP]
      exact mul_le_mul hm1 h1 he hP.le
    calc _ ≤ |eP p * Real.exp z.1 - eP p| := h2
      _ = Real.sqrt ((eP p * Real.exp z.1 - eP p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (eQ p * Real.exp z.2 - eQ p)])

/-- Radius forced by exceeding an energy level. -/
noncomputable def rOf (a b η0 : ℝ) : ℝ := min 1 (Real.sqrt (η0 / (a + b)))

lemma rOf_pos {a b η0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η0) : 0 < rOf a b η0 :=
  lt_min one_pos (Real.sqrt_pos.2 (by positivity))

lemma norm_ge_of_lvG_gt {a b η0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η0) {z : ℝ × ℝ}
    (hz : η0 < lvG a b z) : rOf a b η0 ≤ ‖z‖ := by
  by_contra hcon
  push Not at hcon
  have h1 : ‖z‖ ≤ 1 := hcon.le.trans (min_le_left _ _)
  have h2 := lvG_le ha hb h1
  have h3 : ‖z‖ < Real.sqrt (η0 / (a + b)) := hcon.trans_le (min_le_right _ _)
  have h4 : ‖z‖ ^ 2 < η0 / (a + b) := by
    have := pow_lt_pow_left₀ h3 (norm_nonneg _) (two_ne_zero)
    rwa [Real.sq_sqrt (by positivity)] at this
  have hab : 0 < a + b := by linarith
  rw [lt_div_iff₀ hab] at h4
  nlinarith

lemma logc_ne_zero {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hxe : x ≠ p.equilibrium) :
    logc p x ≠ 0 := by
  intro h
  apply hxe
  rw [← expc_logc p hx1 hx2, h, equilibrium_eq]
  simp [expc]

lemma expc_logc' {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    Params.euclidDist x p.equilibrium = Params.euclidDist (expc p (logc p x)) p.equilibrium := by
  rw [expc_logc p hx1 hx2]

lemma dist_le_norm {z : ℝ × ℝ} (hz : ‖z‖ ≤ 1 / 2) :
    Params.euclidDist (expc p z) p.equilibrium ≤ 3 * max (eP p) (eQ p) * ‖z‖ := by
  rw [norm_prod_eq] at hz ⊢
  have hu : |z.1| ≤ 1 := by linarith [le_max_left |z.1| |z.2|]
  have hv : |z.2| ≤ 1 := by linarith [le_max_right |z.1| |z.2|]
  have e1 := Real.abs_exp_sub_one_le hu
  have e2 := Real.abs_exp_sub_one_le hv
  set M := max (eP p) (eQ p)
  have hP := eP_pos p
  have hQ := eQ_pos p
  have hMP : eP p ≤ M := le_max_left _ _
  have hMQ : eQ p ≤ M := le_max_right _ _
  set W := max |z.1| |z.2|
  have hW1 : |z.1| ≤ W := le_max_left _ _
  have hW2 : |z.2| ≤ W := le_max_right _ _
  have h1 : (eP p * Real.exp z.1 - eP p) ^ 2 ≤ (M * (2 * W)) ^ 2 := by
    rw [show eP p * Real.exp z.1 - eP p = eP p * (Real.exp z.1 - 1) by ring, ← sq_abs, abs_mul,
      abs_of_pos hP]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul hMP (e1.trans (by linarith)) (abs_nonneg _) (hP.le.trans hMP)
  have h2 : (eQ p * Real.exp z.2 - eQ p) ^ 2 ≤ (M * (2 * W)) ^ 2 := by
    rw [show eQ p * Real.exp z.2 - eQ p = eQ p * (Real.exp z.2 - 1) by ring, ← sq_abs, abs_mul,
      abs_of_pos hQ]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul hMQ (e2.trans (by linarith)) (abs_nonneg _) (hQ.le.trans hMQ)
  unfold Params.euclidDist
  simp only [expc, equilibrium_eq]
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hW1
  have hM0 : 0 ≤ M := hP.le.trans hMP
  calc Real.sqrt ((eP p * Real.exp z.1 - eP p) ^ 2 + (eQ p * Real.exp z.2 - eQ p) ^ 2)
      ≤ Real.sqrt ((3 * M * W) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hM0 hW0])
    _ = 3 * M * W := Real.sqrt_sq (by positivity)

/-- **The Lyapunov value in terms of the distance.** -/
theorem Vly_le_dist (i : Fin 2) {θ : ℝ} (hθ : 0 < θ) {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hxe : x ≠ p.equilibrium) :
    Vly (lα p) (lβ p) i θ (logc p x) ≤
      Real.exp (-(θ / 2) * Real.log (min (lα p i) (lβ p i) * phi0)) +
        Real.exp (-(θ / 2) * Real.log (min (lα p i) (lβ p i) / (3 * (3 * max (eP p) (eQ p)) ^ 2))) *
          Real.rpow (Params.euclidDist x p.equilibrium) (-θ) := by
  set w := logc p x
  have hw := logc_ne_zero p hx1 hx2 hxe
  have ha := lα_pos p i
  have hb := lβ_pos p i
  set m := min (lα p i) (lβ p i)
  have hm : 0 < m := lt_min ha hb
  set L := 3 * max (eP p) (eQ p)
  have hL : 0 < L := by have := eP_pos p; have := le_max_left (eP p) (eQ p); positivity
  set d := Params.euclidDist x p.equilibrium
  have hd0 : 0 < d := by
    rw [show d = Params.euclidDist (expc p w) p.equilibrium from expc_logc' p hx1 hx2]
    have := dist_ge_of_norm_ge p (norm_nonneg w) le_rfl
    have hpos : 0 < epsOf p ‖w‖ := epsOf_pos p (norm_pos_iff.2 hw)
    linarith
  have hG := lvG_pos (lα_pos p) (lβ_pos p) i hw
  have hA1 := Real.exp_pos (-(θ / 2) * Real.log (m * phi0))
  have hA2 := Real.exp_pos (-(θ / 2) * Real.log (m / (3 * L ^ 2)))
  have hrp : 0 ≤ Real.rpow d (-θ) := Real.rpow_nonneg hd0.le _
  unfold Vly
  rcases le_or_gt ‖w‖ (1 / 2) with hw2 | hw2
  · -- near the equilibrium
    have h1 := lvG_ge ha hb hw2
    have h2 : d ≤ L * ‖w‖ := by
      rw [show d = Params.euclidDist (expc p w) p.equilibrium from expc_logc' p hx1 hx2]
      exact dist_le_norm p hw2
    have h3 : m / (3 * L ^ 2) * d ^ 2 ≤ lvG (lα p i) (lβ p i) w := by
      have : d ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hd0.le h2 2
      calc m / (3 * L ^ 2) * d ^ 2 ≤ m / (3 * L ^ 2) * (L ^ 2 * ‖w‖ ^ 2) := by gcongr
        _ = m * ‖w‖ ^ 2 / 3 := by field_simp
        _ ≤ _ := h1
    have h4 : Real.exp (-(θ / 2) * Real.log (lvG (lα p i) (lβ p i) w)) ≤
        Real.exp (-(θ / 2) * Real.log (m / (3 * L ^ 2) * d ^ 2)) := by
      apply Real.exp_le_exp.2
      have := Real.log_le_log (by positivity) h3
      nlinarith
    have h5 : Real.exp (-(θ / 2) * Real.log (m / (3 * L ^ 2) * d ^ 2)) =
        Real.exp (-(θ / 2) * Real.log (m / (3 * L ^ 2))) * Real.rpow d (-θ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        show Real.rpow d (-θ) = d ^ (-θ) from rfl, Real.rpow_def_of_pos hd0, ← Real.exp_add]
      congr 1; push_cast; ring
    linarith
  · -- far from the equilibrium
    have h1 := lvG_ge_far ha hb hw2.le
    have h4 : Real.exp (-(θ / 2) * Real.log (lvG (lα p i) (lβ p i) w)) ≤
        Real.exp (-(θ / 2) * Real.log (m * phi0)) := by
      apply Real.exp_le_exp.2
      have := Real.log_le_log (by have := phi0_pos; positivity) h1
      nlinarith
    nlinarith [mul_nonneg hA2.le hrp]

end P1G

section P1H

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
open WantedExt.Biology.SwitchingLotkaVolterraWanted
lemma epow_mono {c c' : ℝ} (hcc : c ≤ c') (r : ℝ≥0∞) : epow c r ≤ epow c' r := by
  unfold epow
  split_ifs
  · exact le_rfl
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right hcc ENNReal.toReal_nonneg

lemma integrand_eq_epow (c : ℝ) (r : ℝ≥0∞) :
    (if r = ⊤ then ⊤ else ENNReal.ofReal (Real.rpow (Real.exp c) r.toReal)) = epow c r := by
  unfold epow
  split_ifs
  · rfl
  · congr 1
    rw [show Real.rpow (Real.exp c) r.toReal = Real.exp c ^ r.toReal from rfl,
      Real.rpow_def_of_pos (Real.exp_pos c), Real.log_exp]

lemma rpow_le_one_add {d θ θ' : ℝ} (hd : 0 < d) (hθ : 0 < θ) (hθθ' : θ ≤ θ') :
    Real.rpow d (-θ) ≤ 1 + Real.rpow d (-θ') := by
  have h1 : 0 ≤ Real.rpow d (-θ') := Real.rpow_nonneg hd.le _
  rcases le_total d 1 with h | h
  · have : Real.rpow d (-θ) ≤ Real.rpow d (-θ') :=
      Real.rpow_le_rpow_of_exponent_ge hd h (by linarith)
    linarith
  · have : Real.rpow d (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
    linarith

/-- **Part 1** (exponential moments of the exit time). -/
theorem part1_main (p : Params)
    (hnoncoll : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
      (p.field 0 z).1 * (p.field 1 z).2 - (p.field 0 z).2 * (p.field 1 z).1 ≠ 0)
    {Ω : Type} [MeasurableSpace Ω]
    (X : Ω → ℝ → ℝ × ℝ) (I : Ω → ℝ → Fin 2)
    (law : (ℝ × ℝ) → Fin 2 → Measure Ω)
    (hprob : ∀ x i, IsProbabilityMeasure (law x i))
    (hImeas : Measurable (Function.uncurry I))
    (hinit : ∀ x i, ∀ᵐ ω ∂(law x i), X ω 0 = x ∧ I ω 0 = i)
    (hpos : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → 0 < (X ω t).1 ∧ 0 < (X ω t).2)
    (hcont : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ContinuousOn (X ω) (Set.Ici 0))
    (hjumps : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ T : ℝ, 0 ≤ T →
        ∃ J : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ J → ContinuousAt (I ω) t)
    (hode : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → ContinuousAt (I ω) t →
        HasDerivAt (X ω) (p.field (I ω t) (X ω t)) t)
    (hswitch : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ (t : ℕ → ℝ), StrictMono t → 0 ≤ t 0 →
      ∀ (s : ℕ → Fin 2), ∀ n : ℕ,
        (law x i).real {ω | ∀ j ≤ n, I ω (t j) = s j} =
          p.transProb i (s 0) (t 0) *
            ∏ j ∈ Finset.range n, p.transProb (s j) (s (j + 1)) (t (j + 1) - t j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 1 < η ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → x ≠ p.equilibrium → ∀ i : Fin 2,
        ∫⁻ ω, (if p.exitTime X ε ω = ⊤ then ⊤
            else ENNReal.ofReal (Real.rpow η (p.exitTime X ε ω).toReal)) ∂(law x i) ≤
          ENNReal.ofReal (C * (1 + Real.rpow (Params.euclidDist x p.equilibrium) (-θ))) := by
  have hα := lα_pos p
  have hβ := lβ_pos p
  have H := fun i => part1_ref hα hβ p.k_pos i (sR_ne_one_of_noncoll p hnoncoll i)
  choose N _hN c η0 θ K hc hη0 hθ hK hbound using H
  set ε := min (epsOf p (rOf (lα p 0) (lβ p 0) (η0 0))) (epsOf p (rOf (lα p 1) (lβ p 1) (η0 1)))
  have hεi : ∀ i, ε ≤ epsOf p (rOf (lα p i) (lβ p i) (η0 i)) := by
    intro i; fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hε : 0 < ε := lt_min (epsOf_pos p (rOf_pos (hα 0) (hβ 0) (hη0 0)))
    (epsOf_pos p (rOf_pos (hα 1) (hβ 1) (hη0 1)))
  set cm := min (c 0) (c 1)
  have hcm : ∀ i, cm ≤ c i := by
    intro i; fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hcm0 : 0 < cm := lt_min (hc 0) (hc 1)
  set θf := max (θ 0) (θ 1)
  have hθf : ∀ i, θ i ≤ θf := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  set A1 := fun i : Fin 2 => Real.exp (-(θ i / 2) * Real.log (min (lα p i) (lβ p i) * phi0))
  set A2 := fun i : Fin 2 => Real.exp (-(θ i / 2) *
    Real.log (min (lα p i) (lβ p i) / (3 * (3 * max (eP p) (eQ p)) ^ 2)))
  set C := 1 + (K 0 * A1 0 + K 0 * A2 0) + (K 1 * A1 1 + K 1 * A2 1)
  have hA1 : ∀ i, 0 < A1 i := fun i => Real.exp_pos _
  have hA2 : ∀ i, 0 < A2 i := fun i => Real.exp_pos _
  have hCi : ∀ i, 1 + (K i * A1 i + K i * A2 i) ≤ C := by
    intro i
    have h0 : 0 ≤ K 0 * A1 0 + K 0 * A2 0 :=
        by have := hK 0; have := hA1 0; have := hA2 0; positivity
    have h1 : 0 ≤ K 1 * A1 1 + K 1 * A2 1 :=
        by have := hK 1; have := hA1 1; have := hA2 1; positivity
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [C]; linarith
    · simp only [C]; linarith
  have hC : 0 < C := by
    have := hCi 0; have : 0 ≤ K 0 * A1 0 + K 0 * A2 0 := by
      have := hK 0; have := hA1 0; have := hA2 0; positivity
    linarith
  refine ⟨ε, hε, Real.exp cm,
      by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hcm0, θf, lt_max_of_lt_left (hθ 0), C, hC,
          ?_⟩
  intro x hx1 hx2 hxe i
  have := hprob x i
  obtain ⟨Hh, hHm, hHlaw, hHae⟩ := process_repr p (law x i) X I hImeas x i (hinit x i)
    (hpos x i hx1 hx2) (hcont x i hx1 hx2) (hjumps x i hx1 hx2) (hode x i hx1 hx2)
    (hswitch x i hx1 hx2)
  have hfl : flL p = nfl hα hβ := rfl
  rw [hfl] at hHae
  set far : ℝ × ℝ → Prop := fun z => ε ≤ Params.euclidDist (expc p z) p.equilibrium
  have hfar : ∀ z, η0 i < lvG (lα p i) (lβ p i) z → far z := by
    intro z hz
    have h1 := norm_ge_of_lvG_gt (hα i) (hβ i) (hη0 i) hz
    exact (hεi i).trans (dist_ge_of_norm_ge p (rOf_pos (hα i) (hβ i) (hη0 i)).le h1)
  have hpt : ∀ᵐ ω ∂(law x i), (if p.exitTime X ε ω = ⊤ then ⊤
      else ENNReal.ofReal (Real.rpow (Real.exp cm) (p.exitTime X ε ω).toReal)) ≤
      gbound hα hβ i (N i) (c i) (η0 i) (logc p x) (Hh ω) := by
    filter_upwards [hHae] with ω hω
    rw [integrand_eq_epow]
    have hexit : p.exitTime X ε ω = rexit far (swPath (nfl hα hβ) (logc p x) i (Hh ω)) := by
      unfold Params.exitTime rexit
      congr 1
      ext r
      simp only [Set.mem_ofPred_eq, far]
      constructor
      · rintro ⟨t, ht, hr, hd⟩; exact ⟨t, ht, hr, by rw [← hω.2 t ht]; exact hd⟩
      · rintro ⟨t, ht, hr, hd⟩; exact ⟨t, ht, hr, by rw [hω.2 t ht]; exact hd⟩
    rw [hexit]
    exact (epow_mono (hcm i) _).trans (exit_le_gbound hα hβ i (N i) (c i) (η0 i) (logc p x)
      (hc i).le hfar hω.1)
  calc ∫⁻ ω, (if p.exitTime X ε ω = ⊤ then ⊤
          else ENNReal.ofReal (Real.rpow (Real.exp cm) (p.exitTime X ε ω).toReal)) ∂(law x i)
      ≤ ∫⁻ ω, gbound hα hβ i (N i) (c i) (η0 i) (logc p x) (Hh ω) ∂(law x i) := lintegral_mono_ae
          hpt
    _ = ∫⁻ h, gbound hα hβ i (N i) (c i) (η0 i) (logc p x) h ∂refMeasure p.k i := by
        rw [← hHlaw, lintegral_map (measurable_gbound hα hβ i _ _ _ _) hHm]
    _ ≤ 1 + ENNReal.ofReal (K i * Vly (lα p) (lβ p) i (θ i) (logc p x)) :=
        hbound i (logc p x) (logc_ne_zero p hx1 hx2 hxe)
    _ ≤ ENNReal.ofReal (C * (1 + Real.rpow (Params.euclidDist x p.equilibrium) (-θf))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg (hK i)
          (by unfold Vly; positivity))]
        apply ENNReal.ofReal_le_ofReal
        have hV := Vly_le_dist p i (hθ i) hx1 hx2 hxe
        set d := Params.euclidDist x p.equilibrium
        have hd0 : 0 < d := by
          change 0 < Params.euclidDist x p.equilibrium
          rw [expc_logc' p hx1 hx2]
          have := dist_ge_of_norm_ge p (norm_nonneg (logc p x)) le_rfl
          have := epsOf_pos p (norm_pos_iff.2 (logc_ne_zero p hx1 hx2 hxe))
          linarith
        have hr := rpow_le_one_add hd0 (hθ i) (hθf i)
        have hr0 : 0 ≤ Real.rpow d (-θf) := Real.rpow_nonneg hd0.le _
        have hKi := hK i
        have h1 : K i * Vly (lα p) (lβ p) i (θ i) (logc p x) ≤
            K i * A1 i + K i * A2 i * (1 + Real.rpow d (-θf)) := by
          calc K i * Vly (lα p) (lβ p) i (θ i) (logc p x)
              ≤ K i * (A1 i + A2 i * Real.rpow d (-θ i)) := mul_le_mul_of_nonneg_left hV hKi
            _ ≤ K i * (A1 i + A2 i * (1 + Real.rpow d (-θf))) := by
                gcongr
            _ = _ := by ring
        have h2 := hCi i
        have hA1i := hA1 i
        have hA2i := hA2 i
        nlinarith [mul_nonneg (mul_nonneg hKi hA1i.le) hr0, mul_nonneg (mul_nonneg hKi hA2i.le) hr0]

end P1H

section P2D

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # Part 2, deterministic: scalar rate lemmas with finitely many exceptional points -/

/-- Monotonicity from a nonnegative derivative off a finite set. -/
lemma le_of_deriv_nonneg_fin {f : ℝ → ℝ} (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) →
      (∀ r ∈ Ioo a b, r ∉ S → ∃ d, 0 ≤ d ∧ HasDerivAt f d r) → f a ≤ f b := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab hc hd
    have hmono : MonotoneOn f (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      · intro r hr
        rw [interior_Icc] at hr
        obtain ⟨d, -, hd⟩ := hd r hr (Finset.notMem_empty r)
        exact hd.differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        obtain ⟨d, hd0, hd⟩ := hd r hr (Finset.notMem_empty r)
        rw [hd.deriv]; exact hd0
    exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  | insert s S hs ih =>
    intro a b hab hc hd
    by_cases hsab : s ∈ Ioo a b
    · have h1 : f a ≤ f s := ih hsab.1.le (hc.mono (Icc_subset_Icc le_rfl hsab.2.le)) (by
        intro r hr hrS
        refine hd r ⟨hr.1, hr.2.trans hsab.2⟩ ?_
        rw [Finset.mem_insert, not_or]; exact ⟨hr.2.ne, hrS⟩)
      have h2 : f s ≤ f b := ih hsab.2.le (hc.mono (Icc_subset_Icc hsab.1.le le_rfl)) (by
        intro r hr hrS
        refine hd r ⟨hsab.1.trans hr.1, hr.2⟩ ?_
        rw [Finset.mem_insert, not_or]; exact ⟨hr.1.ne', hrS⟩)
      exact h1.trans h2
    · refine ih hab hc ?_
      intro r hr hrS
      refine hd r hr ?_
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hsab (h ▸ hr), hrS⟩

lemma rate_lower {f : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t) (hc : ContinuousOn f (Icc s t)) (S : Finset
    ℝ)
    (hd : ∀ r ∈ Ioo s t, r ∉ S → ∃ d, c ≤ d ∧ HasDerivAt f d r) : f s + c * (t - s) ≤ f t := by
  have := le_of_deriv_nonneg_fin (f := fun r => f r - c * r) S hst
    (hc.sub (continuousOn_const.mul continuousOn_id)) (by
      intro r hr hrS
      obtain ⟨d, hcd, hd⟩ := hd r hr hrS
      exact ⟨d - c * 1, by linarith, hd.sub ((hasDerivAt_id r).const_mul c)⟩)
  linarith

lemma rate_upper {f : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t) (hc : ContinuousOn f (Icc s t)) (S : Finset
    ℝ)
    (hd : ∀ r ∈ Ioo s t, r ∉ S → ∃ d, d ≤ c ∧ HasDerivAt f d r) : f t ≤ f s + c * (t - s) := by
  have := rate_lower (f := fun r => -f r) (c := -c) hst hc.neg S (by
    intro r hr hrS
    obtain ⟨d, hdc, hd⟩ := hd r hr hrS
    exact ⟨-d, by linarith, hd.neg⟩)
  linarith

/-- First time a continuous function reaches a level. -/
lemma first_hit {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a < c)
    (hb : c ≤ f b) : ∃ τ ∈ Ioc a b, f τ = c ∧ ∀ t ∈ Ico a τ, f t < c := by
  set A := {t ∈ Icc a b | c ≤ f t}
  have hA : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : A.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hbdd : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf A
  have hτA : τ ∈ A := hA.csInf_mem hne hbdd
  have hτa : a ≤ τ := le_csInf hne fun t ht => ht.1.1
  have hτne : τ ≠ a := by
    intro h; have := hτA.2; rw [h] at this; linarith
  have hτa' : a < τ := lt_of_le_of_ne hτa (Ne.symm hτne)
  have hbelow : ∀ t ∈ Ico a τ, f t < c := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have : τ ≤ t := csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hτA.1.2⟩, hcon⟩
    linarith [ht.2]
  refine ⟨τ, ⟨hτa', hτA.1.2⟩, ?_, hbelow⟩
  apply le_antisymm _ hτA.2
  -- continuity from the left
  have hcw : ContinuousWithinAt f (Ico a τ) τ :=
    (hf τ hτA.1).mono (fun t ht => ⟨ht.1, ht.2.le.trans hτA.1.2⟩)
  have hcl : τ ∈ closure (Ico a τ) := by
    rw [closure_Ico hτne.symm]; exact ⟨hτa, le_rfl⟩
  exact hcw.closure_le hcl continuousWithinAt_const (fun t ht => (hbelow t ht).le)

/-! # The leg engine -/

/-- **Generic quadrant leg.** `p` is the coordinate that decreases to `0`, `q` the one that
grows. -/
theorem leg_engine {p q : ℝ → ℝ} {t0 c C : ℝ} {A B : ℝ → ℝ} (hc : 0 < c) (hC : 0 < C)
    (hAm : Monotone A) (hA0 : ∀ x, 0 < x → 0 < A x) (hBm : Monotone B) (hB0 : ∀ x, 0 < x → 0 < B x)
    (hBe : ∀ x, 0 ≤ x → B x ≤ Real.exp x) (hB0' : 0 ≤ B 0)
    (hpc : ContinuousOn p (Ici t0)) (hqc : ContinuousOn q (Ici t0))
    (hD : ∀ T, ∃ S : Finset ℝ, ∀ r, t0 < r → r < T → r ∉ S → ∃ dp dq, HasDerivAt p dp r ∧
      HasDerivAt q dq r ∧ (0 ≤ p r → c * A (p r) ≤ dq) ∧
      (0 ≤ q r → -(C * B (q r)) ≤ dp ∧ dp ≤ -(c * B (q r))))
    (hp0 : 0 < p t0) (hq0 : 0 ≤ q t0) :
    ∃ t1, t0 < t1 ∧ p t1 = 0 ∧ q t0 ≤ q t1 ∧ 0 < q t1 ∧
      c * A (p t0 / 2) * p t0 / (2 * C) ≤ q t1 * Real.exp (q t1) := by
  have hpc' : ∀ s t, t0 ≤ s → ContinuousOn p (Icc s t) := fun s t hs =>
    hpc.mono fun r hr => le_trans hs hr.1
  have hqc' : ∀ s t, t0 ≤ s → ContinuousOn q (Icc s t) := fun s t hs =>
    hqc.mono fun r hr => le_trans hs hr.1
  -- generic rate statements on an interval
  have hqrate : ∀ s t k, t0 ≤ s → s ≤ t → (∀ r ∈ Ioo s t, 0 ≤ p r ∧ k ≤ c * A (p r)) →
      q s + k * (t - s) ≤ q t := by
    intro s t k hs hst hk
    obtain ⟨S, hS⟩ := hD (t + 1)
    refine rate_lower hst (hqc' s t hs) S ?_
    intro r hr hrS
    obtain ⟨dp, dq, -, hdq, hq, -⟩ := hS r (lt_of_le_of_lt hs hr.1) (by linarith [hr.2]) hrS
    exact ⟨dq, (hk r hr).2.trans (hq (hk r hr).1), hdq⟩
  have hprate_up : ∀ s t k, t0 ≤ s → s ≤ t → (∀ r ∈ Ioo s t, 0 ≤ q r ∧ c * B (q r) ≥ k) →
      p t ≤ p s + (-k) * (t - s) := by
    intro s t k hs hst hk
    obtain ⟨S, hS⟩ := hD (t + 1)
    refine rate_upper hst (hpc' s t hs) S ?_
    intro r hr hrS
    obtain ⟨dp, dq, hdp, -, -, hp⟩ := hS r (lt_of_le_of_lt hs hr.1) (by linarith [hr.2]) hrS
    exact ⟨dp, by linarith [(hp (hk r hr).1).2, (hk r hr).2], hdp⟩
  have hprate_lo : ∀ s t k, t0 ≤ s → s ≤ t → (∀ r ∈ Ioo s t, 0 ≤ q r ∧ C * B (q r) ≤ k) →
      p s + (-k) * (t - s) ≤ p t := by
    intro s t k hs hst hk
    obtain ⟨S, hS⟩ := hD (t + 1)
    refine rate_lower hst (hpc' s t hs) S ?_
    intro r hr hrS
    obtain ⟨dp, dq, hdp, -, -, hp⟩ := hS r (lt_of_le_of_lt hs hr.1) (by linarith [hr.2]) hrS
    exact ⟨dp, by linarith [(hp (hk r hr).1).1, (hk r hr).2], hdp⟩
  -- on an interval where `p > 0`, `q` is nondecreasing and `p` nonincreasing
  have hqmono : ∀ s t, t0 ≤ s → s ≤ t → (∀ r ∈ Ioo s t, 0 < p r) → q s ≤ q t := by
    intro s t hs hst hp
    have := hqrate s t 0 hs hst (fun r hr => ⟨(hp r hr).le, by
      have := hA0 _ (hp r hr); positivity⟩)
    linarith
  -- 1. the exit exists
  have hexit : ∃ te, t0 ≤ te ∧ p te ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hpos : ∀ t, t0 ≤ t → 0 < p t := fun t ht => hcon t ht
    have hqge : ∀ t, t0 ≤ t → q t0 ≤ q t := fun t ht =>
      hqmono t0 t le_rfl ht (fun r hr => hpos r hr.1.le)
    have hpmono : ∀ s t, t0 ≤ s → s ≤ t → p t ≤ p s := by
      intro s t hs hst
      have := hprate_up s t 0 hs hst (fun r hr => ⟨hq0.trans (hqge r (hs.trans hr.1.le)), by
        have := hB0' ; have hBq : 0 ≤ B (q r) := hB0'.trans (hBm (hq0.trans (hqge r (hs.trans
            hr.1.le))))
        positivity⟩)
      linarith
    set t' := t0 + 1
    have hpt' := hpos t' (by linarith)
    have hk1 : 0 < c * A (p t') := mul_pos hc (hA0 _ hpt')
    have hqt' : q t0 + c * A (p t') * (t' - t0) ≤ q t' :=
      hqrate t0 t' _ le_rfl (by linarith) (fun r hr => ⟨(hpos r hr.1.le).le, by
        have := hpmono r t' hr.1.le hr.2.le
        exact mul_le_mul_of_nonneg_left (hAm this) hc.le⟩)
    have hq1 : 0 < q t' := by simp only [t'] at hqt'; nlinarith
    have hk2 : 0 < c * B (q t') := mul_pos hc (hB0 _ hq1)
    set s := p t' / (c * B (q t')) + 1
    have hs : 0 < s := by positivity
    have := hprate_up t' (t' + s) (c * B (q t')) (by linarith) (by linarith) (fun r hr => by
      have hqr := hqmono t' r (by linarith) hr.1.le (fun x hx => hpos x (by linarith [hx.1]))
      exact ⟨hq1.le.trans hqr, mul_le_mul_of_nonneg_left (hBm hqr) hc.le⟩)
    have hps := hpos (t' + s) (by linarith)
    have : -(c * B (q t')) * (t' + s - t') = -(p t') - c * B (q t') := by
      have hne : c * B (q t') ≠ 0 := hk2.ne'
      rw [show t' + s - t' = s
          by ring, show s = p t' / (c * B (q t')) + 1 from rfl, neg_mul, mul_add,
        mul_div_cancel₀ _ hne]
      ring
    linarith
  obtain ⟨te, hte, hpte⟩ := hexit
  -- 2. the first exit
  obtain ⟨τ, ⟨hτ0, hτe⟩, hpτ, hbelow⟩ := first_hit (f := fun t => -p t) (c := 0) hte
    (hpc' t0 te le_rfl).neg (by simp only [neg_lt_zero]; exact hp0)
        (by show (0 : ℝ) ≤ -p te; linarith)
  simp only [neg_eq_zero] at hpτ
  have hppos : ∀ t ∈ Ico t0 τ, 0 < p t := fun t ht => by exact neg_lt_zero.1 (hbelow t ht)
  -- 3. `q` is nondecreasing on the leg
  have hqle : ∀ r ∈ Icc t0 τ, q t0 ≤ q r ∧ q r ≤ q τ := by
    intro r hr
    exact ⟨hqmono t0 r le_rfl hr.1 (fun x hx => hppos x ⟨hx.1.le, hx.2.trans_le hr.2⟩),
      hqmono r τ hr.1 hr.2 (fun x hx => hppos x ⟨hr.1.trans hx.1.le, hx.2⟩)⟩
  -- 4. the half-way time
  obtain ⟨th, ⟨hth0, hthτ⟩, hpth, hbelow2⟩ := first_hit (f := fun t => -p t) hτ0.le
    (hpc' t0 τ le_rfl).neg (c := -(p t0 / 2)) (by simp; linarith) (by simp [hpτ]; linarith)
  simp only [neg_inj] at hpth
  have hphalf : ∀ t ∈ Ico t0 th, p t0 / 2 < p t := fun t ht => by
    have := hbelow2 t ht; simp at this; linarith
  set Qx := q τ
  -- 5. the rates
  have hr1 : p t0 + -(C * Real.exp Qx) * (th - t0) ≤ p th :=
    hprate_lo t0 th _ le_rfl hth0.le (fun r hr => by
      have hrl : r ∈ Icc t0 τ := ⟨hr.1.le, hr.2.le.trans hthτ⟩
      have hq := hqle r hrl
      refine ⟨hq0.trans hq.1, ?_⟩
      exact mul_le_mul_of_nonneg_left ((hBe _ (hq0.trans hq.1)).trans (Real.exp_le_exp.2 hq.2))
          hC.le)
  have hr2 : q t0 + c * A (p t0 / 2) * (th - t0) ≤ q th :=
    hqrate t0 th _ le_rfl hth0.le (fun r hr => by
      have := hphalf r ⟨hr.1.le, hr.2⟩
      exact ⟨by linarith, mul_le_mul_of_nonneg_left (hAm this.le) hc.le⟩)
  have hqth : q th ≤ Qx := (hqle th ⟨hth0.le, hthτ⟩).2
  have hApos : 0 < c * A (p t0 / 2) := mul_pos hc (hA0 _ (by linarith))
  have hQpos : 0 < Qx := by nlinarith
  refine ⟨τ, hτ0, hpτ, (hqle τ ⟨hτ0.le, le_rfl⟩).1, hQpos, ?_⟩
  have h1 : p t0 / 2 ≤ C * Real.exp Qx * (th - t0) := by linarith
  have h2 : c * A (p t0 / 2) * (th - t0) ≤ Qx := by linarith
  have hE := Real.exp_pos Qx
  rw [div_le_iff₀ (by positivity)]
  calc c * A (p t0 / 2) * p t0 = 2 * (c * A (p t0 / 2)) * (p t0 / 2) := by ring
    _ ≤ 2 * (c * A (p t0 / 2)) * (C * Real.exp Qx * (th - t0)) := by gcongr
    _ = 2 * C * Real.exp Qx * (c * A (p t0 / 2) * (th - t0)) := by ring
    _ ≤ 2 * C * Real.exp Qx * Qx := by gcongr
    _ = Qx * Real.exp Qx * (2 * C) := by ring

/-! # Paths driven by the two Lotka–Volterra fields -/

/-- A continuous path following one of the two fields off finitely many times per bounded
interval. -/
structure LVPath (α β : Fin 2 → ℝ) (W : ℝ → ℝ × ℝ) (a : ℝ) : Prop where
  cont : ContinuousOn W (Ici a)
  deriv : ∀ T, ∃ S : Finset ℝ, ∀ t, a < t → t < T → t ∉ S →
    ∃ j : Fin 2, HasDerivAt W (lvf (α j) (β j) (W t)) t

lemma LVPath.mono {α β : Fin 2 → ℝ} {W : ℝ → ℝ × ℝ} {a : ℝ} (hW : LVPath α β W a) {b : ℝ} (hab : a ≤
    b) :
    LVPath α β W b where
  cont := hW.cont.mono (Ici_subset_Ici.2 hab)
  deriv T := by
    obtain ⟨S, hS⟩ := hW.deriv T
    exact ⟨S, fun t ht htT htS => hS t (lt_of_le_of_lt hab ht) htT htS⟩

/-- The two growth profiles. -/
noncomputable def E1 (x : ℝ) : ℝ := Real.exp x - 1
noncomputable def E2 (x : ℝ) : ℝ := 1 - Real.exp (-x)

lemma E1_mono : Monotone E1 := fun x y h => by unfold E1; linarith [Real.exp_le_exp.2 h]
lemma E2_mono : Monotone E2 := fun x y h
    => by unfold E2; linarith [Real.exp_le_exp.2 (neg_le_neg h)]
lemma E1_pos {x : ℝ} (hx : 0 < x) : 0 < E1 x := by unfold E1; linarith [Real.add_one_lt_exp hx.ne']
lemma E2_pos {x : ℝ} (hx : 0 < x) : 0 < E2 x := by
  unfold E2; have := Real.exp_lt_exp.2 (neg_lt_zero.2 hx); rw [Real.exp_zero] at this; linarith
lemma E1_le {x : ℝ} (_hx : 0 ≤ x) : E1 x ≤ Real.exp x := by unfold E1; linarith
lemma E2_le {x : ℝ} (hx : 0 ≤ x) : E2 x ≤ Real.exp x := by
  unfold E2; have := Real.one_le_exp hx; have := Real.exp_pos (-x); linarith
lemma E1_zero : E1 0 = 0 := by simp [E1]
lemma E2_zero : E2 0 = 0 := by simp [E2]

/-- Uniform rate constants. -/
noncomputable def clo (α β : Fin 2 → ℝ) : ℝ := min (min (α 0) (α 1)) (min (β 0) (β 1))
noncomputable def chi (α β : Fin 2 → ℝ) : ℝ := max (max (α 0) (α 1)) (max (β 0) (β 1))

lemma clo_pos {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) : 0 < clo α β :=
  lt_min (lt_min (hα 0) (hα 1)) (lt_min (hβ 0) (hβ 1))

lemma clo_le_α {α β : Fin 2 → ℝ} (j : Fin 2) : clo α β ≤ α j := by
  unfold clo; fin_cases j
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
lemma clo_le_β {α β : Fin 2 → ℝ} (j : Fin 2) : clo α β ≤ β j := by
  unfold clo; fin_cases j
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
lemma α_le_chi {α β : Fin 2 → ℝ} (j : Fin 2) : α j ≤ chi α β := by
  unfold chi; fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
lemma β_le_chi {α β : Fin 2 → ℝ} (j : Fin 2) : β j ≤ chi α β := by
  unfold chi; fin_cases j
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Generic leg for a path.** -/
theorem leg_of_path {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {W : ℝ → ℝ × ℝ} {a :
    ℝ}
    (hW : LVPath α β W a) (ℓp ℓq : ℝ × ℝ →L[ℝ] ℝ) {A B : ℝ → ℝ} (hAm : Monotone A)
    (hA0 : ∀ x, 0 < x → 0 < A x) (hBm : Monotone B) (hB0 : ∀ x, 0 < x → 0 < B x)
    (hBe : ∀ x, 0 ≤ x → B x ≤ Real.exp x) (hB0' : B 0 = 0) (hA0' : A 0 = 0) (kp kq : Fin 2 → ℝ)
    (hkp : ∀ j, clo α β ≤ kp j ∧ kp j ≤ chi α β) (hkq : ∀ j, clo α β ≤ kq j ∧ kq j ≤ chi α β)
    (hq : ∀ j w, ℓq (lvf (α j) (β j) w) = kq j * A (ℓp w))
    (hp : ∀ j w, ℓp (lvf (α j) (β j) w) = -(kp j * B (ℓq w)))
    {t0 : ℝ} (ht0 : a ≤ t0) (hp0 : 0 < ℓp (W t0)) (hq0 : 0 ≤ ℓq (W t0)) :
    ∃ t1, t0 < t1 ∧ ℓp (W t1) = 0 ∧ ℓq (W t0) ≤ ℓq (W t1) ∧ 0 < ℓq (W t1) ∧
      clo α β * A (ℓp (W t0) / 2) * ℓp (W t0) / (2 * chi α β) ≤ ℓq (W t1) * Real.exp (ℓq (W t1)) :=
          by
  have hc := clo_pos hα hβ
  have hC : 0 < chi α β := hc.trans_le ((hkp 0).1.trans (hkp 0).2)
  have hW' := hW.mono ht0
  have hAnn : ∀ x, 0 ≤ x → 0 ≤ A x := fun x hx => hA0' ▸ hAm hx
  have hBnn : ∀ x, 0 ≤ x → 0 ≤ B x := fun x hx => hB0' ▸ hBm hx
  refine leg_engine (p := fun t => ℓp (W t)) (q := fun t => ℓq (W t)) hc hC hAm hA0 hBm hB0 hBe
    (hB0'.symm ▸ le_rfl) (ℓp.continuous.comp_continuousOn hW'.cont) (ℓq.continuous.comp_continuousOn
        hW'.cont)
    ?_ hp0 hq0
  intro T
  obtain ⟨S, hS⟩ := hW'.deriv T
  refine ⟨S, fun r hr hrT hrS => ?_⟩
  obtain ⟨j, hj⟩ := hS r hr hrT hrS
  refine ⟨ℓp (lvf (α j) (β j) (W r)), ℓq (lvf (α j) (β j) (W r)),
    ℓp.hasFDerivAt.comp_hasDerivAt r hj, ℓq.hasFDerivAt.comp_hasDerivAt r hj, ?_, ?_⟩
  · intro hpr
    rw [hq]
    exact mul_le_mul_of_nonneg_right (hkq j).1 (hAnn _ hpr)
  · intro hqr
    rw [hp]
    have hb := hBnn _ hqr
    constructor
    · have := mul_le_mul_of_nonneg_right (hkp j).2 hb; linarith
    · have := mul_le_mul_of_nonneg_right (hkp j).1 hb; linarith

end P2D

section P2E

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # The four quadrant legs -/

section Legs

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {W : ℝ → ℝ × ℝ} {a : ℝ}
  (hW : LVPath α β W a)

local notation "ℓu" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "ℓv" => ContinuousLinearMap.snd ℝ ℝ ℝ

include hα hβ hW

lemma leg1 {t0 : ℝ} (ht0 : a ≤ t0) (hu : 0 < (W t0).1) (hv : 0 ≤ (W t0).2) :
    ∃ t1, t0 < t1 ∧ (W t1).1 = 0 ∧ (W t0).2 ≤ (W t1).2 ∧ 0 < (W t1).2 ∧
      clo α β * E1 ((W t0).1 / 2) * (W t0).1 / (2 * chi α β) ≤ (W t1).2 * Real.exp (W t1).2 := by
  have := leg_of_path hα hβ hW ℓu ℓv E1_mono (fun x hx => E1_pos hx) E1_mono (fun x hx => E1_pos hx)
    (fun x hx => E1_le hx) E1_zero E1_zero α β (fun j => ⟨clo_le_α j, α_le_chi j⟩)
    (fun j => ⟨clo_le_β j, β_le_chi j⟩) (fun j w => by simp [lvf, E1]) (fun j w
        => by simp [lvf, E1]; ring)
    ht0 hu hv
  simpa using this

lemma leg2 {t0 : ℝ} (ht0 : a ≤ t0) (hu : (W t0).1 ≤ 0) (hv : 0 < (W t0).2) :
    ∃ t1, t0 < t1 ∧ (W t1).2 = 0 ∧ (W t1).1 ≤ (W t0).1 ∧ (W t1).1 < 0 ∧
      clo α β * E1 ((W t0).2 / 2) * (W t0).2 / (2 * chi α β) ≤ (-(W t1).1) * Real.exp (-(W t1).1) :=
          by
  have := leg_of_path hα hβ hW ℓv (-ℓu) E1_mono (fun x hx => E1_pos hx) E2_mono (fun x hx => E2_pos
      hx)
    (fun x hx => E2_le hx) E2_zero E1_zero β α (fun j => ⟨clo_le_β j, β_le_chi j⟩)
    (fun j => ⟨clo_le_α j, α_le_chi j⟩) (fun j w => by simp [lvf, E1]; ring)
    (fun j w => by simp [lvf, E2]; ring) ht0 hv (by simpa using hu)
  obtain ⟨t1, h1, h2, h3, h4, h5⟩ := this
  simp only [ContinuousLinearMap.coe_snd', neg_apply,
    ContinuousLinearMap.coe_fst'] at h2 h3 h4 h5
  exact ⟨t1, h1, h2, by linarith, by linarith, h5⟩

lemma leg3 {t0 : ℝ} (ht0 : a ≤ t0) (hu : (W t0).1 < 0) (hv : (W t0).2 ≤ 0) :
    ∃ t1, t0 < t1 ∧ (W t1).1 = 0 ∧ (W t1).2 ≤ (W t0).2 ∧ (W t1).2 < 0 ∧
      clo α β * E2 (-(W t0).1 / 2) * (-(W t0).1) / (2 * chi α β) ≤ (-(W t1).2) * Real.exp (-(W
          t1).2) := by
  have := leg_of_path hα hβ hW (-ℓu) (-ℓv) E2_mono (fun x hx => E2_pos hx) E2_mono (fun x hx
      => E2_pos hx)
    (fun x hx => E2_le hx) E2_zero E2_zero α β (fun j => ⟨clo_le_α j, α_le_chi j⟩)
    (fun j => ⟨clo_le_β j, β_le_chi j⟩) (fun j w => by simp [lvf, E2]; ring)
    (fun j w => by simp [lvf, E2]) ht0 (by simpa using hu) (by simpa using hv)
  obtain ⟨t1, h1, h2, h3, h4, h5⟩ := this
  simp only [neg_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at h2 h3 h4 h5
  exact ⟨t1, h1, by linarith, by linarith, by linarith, h5⟩

lemma leg4 {t0 : ℝ} (ht0 : a ≤ t0) (hu : 0 ≤ (W t0).1) (hv : (W t0).2 < 0) :
    ∃ t1, t0 < t1 ∧ (W t1).2 = 0 ∧ (W t0).1 ≤ (W t1).1 ∧ 0 < (W t1).1 ∧
      clo α β * E2 (-(W t0).2 / 2) * (-(W t0).2) / (2 * chi α β) ≤ (W t1).1 * Real.exp (W t1).1 :=
          by
  have := leg_of_path hα hβ hW (-ℓv) ℓu E2_mono (fun x hx => E2_pos hx) E1_mono (fun x hx => E1_pos
      hx)
    (fun x hx => E1_le hx) E1_zero E2_zero β α (fun j => ⟨clo_le_β j, β_le_chi j⟩)
    (fun j => ⟨clo_le_α j, α_le_chi j⟩) (fun j w => by simp [lvf, E2])
    (fun j w => by simp [lvf, E1]) ht0 (by simpa using hv) hu
  obtain ⟨t1, h1, h2, h3, h4, h5⟩ := this
  simp only [neg_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at h2 h3 h4 h5
  exact ⟨t1, h1, by linarith, h3, h4, h5⟩

end Legs

/-! # From the leg bounds to unboundedness of every half-axis -/

lemma big_of_bound {A : ℝ → ℝ} (hAm : Monotone A) (hA1 : 0 < A 1) {c C : ℝ} (hc : 0 < c) (hC : 0 <
    C)
    (M : ℝ) : ∃ L, 0 < L ∧ ∀ P Q : ℝ, L ≤ P → 0 < Q → c * A (P / 2) * P / (2 * C) ≤ Q * Real.exp Q →
      M ≤ Q := by
  set K := 2 * C * (|M| * Real.exp |M|) / (c * A 1) + 1
  refine ⟨max 2 K, by positivity, fun P Q hP hQ hb => ?_⟩
  by_contra hcon
  push Not at hcon
  have hM : 0 < M := hQ.trans hcon
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hP
  have hPK : K ≤ P := (le_max_right _ _).trans hP
  have hA : A 1 ≤ A (P / 2) := hAm (by linarith)
  have h1 : Q * Real.exp Q < M * Real.exp M := by
    have := Real.exp_lt_exp.2 hcon
    calc Q * Real.exp Q < M * Real.exp Q := by gcongr
      _ ≤ M * Real.exp M := by gcongr
  have h2 : c * A 1 * P / (2 * C) ≤ c * A (P / 2) * P / (2 * C) := by gcongr
  have h3 : M * Real.exp M < c * A 1 * P / (2 * C) := by
    rw [lt_div_iff₀ (by positivity)]
    have hK : 2 * C * (M * Real.exp M) / (c * A 1) < P := by
      have : K = 2 * C * (M * Real.exp M) / (c * A 1) + 1 := by simp only [K, abs_of_pos hM]
      linarith
    rw [div_lt_iff₀ (by positivity)] at hK
    nlinarith
  linarith

section Axes

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {W : ℝ → ℝ × ℝ} {a : ℝ}
  (hW : LVPath α β W a) (T : ℝ)

/-- Far crossings of the four half-axes after time `T`. -/
def Ax1 (W : ℝ → ℝ × ℝ) (T M : ℝ) : Prop := ∃ t, T ≤ t ∧ (W t).2 = 0 ∧ M ≤ (W t).1
def Ax2 (W : ℝ → ℝ × ℝ) (T M : ℝ) : Prop := ∃ t, T ≤ t ∧ (W t).1 = 0 ∧ M ≤ (W t).2
def Ax3 (W : ℝ → ℝ × ℝ) (T M : ℝ) : Prop := ∃ t, T ≤ t ∧ (W t).2 = 0 ∧ (W t).1 ≤ -M
def Ax4 (W : ℝ → ℝ × ℝ) (T M : ℝ) : Prop := ∃ t, T ≤ t ∧ (W t).1 = 0 ∧ (W t).2 ≤ -M

lemma Ax1_mono {W : ℝ → ℝ × ℝ} {T M M' : ℝ} (h : M' ≤ M) : Ax1 W T M → Ax1 W T M' :=
  fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, h.trans h3⟩
lemma Ax2_mono {W : ℝ → ℝ × ℝ} {T M M' : ℝ} (h : M' ≤ M) : Ax2 W T M → Ax2 W T M' :=
  fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, h.trans h3⟩
lemma Ax3_mono {W : ℝ → ℝ × ℝ} {T M M' : ℝ} (h : M' ≤ M) : Ax3 W T M → Ax3 W T M' :=
  fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, by linarith⟩
lemma Ax4_mono {W : ℝ → ℝ × ℝ} {T M M' : ℝ} (h : M' ≤ M) : Ax4 W T M → Ax4 W T M' :=
  fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, by linarith⟩

include hα hβ in
lemma chi_pos : 0 < chi α β := (clo_pos hα hβ).trans_le ((clo_le_α 0).trans (α_le_chi 0))

include hα hβ in
lemma S12 (M : ℝ) : ∃ L, 0 < L ∧ ∀ {W : ℝ → ℝ × ℝ} {a T : ℝ}, LVPath α β W a → a ≤ T →
    Ax1 W T L → Ax2 W T M := by
  obtain ⟨L, hL, hb⟩ := big_of_bound E1_mono (E1_pos one_pos) (clo_pos hα hβ) (chi_pos hα hβ) M
  refine ⟨L, hL, fun {W a T} hW haT ⟨t, hTt, hv, hu⟩ => ?_⟩
  obtain ⟨t1, ht1, h1, -, h3, h4⟩ := leg1 hα hβ hW (haT.trans hTt) (hL.trans_le hu) hv.ge
  exact ⟨t1, hTt.trans ht1.le, h1, hb _ _ hu h3 h4⟩

include hα hβ in
lemma S23 (M : ℝ) : ∃ L, 0 < L ∧ ∀ {W : ℝ → ℝ × ℝ} {a T : ℝ}, LVPath α β W a → a ≤ T →
    Ax2 W T L → Ax3 W T M := by
  obtain ⟨L, hL, hb⟩ := big_of_bound E1_mono (E1_pos one_pos) (clo_pos hα hβ) (chi_pos hα hβ) M
  refine ⟨L, hL, fun {W a T} hW haT ⟨t, hTt, hu, hv⟩ => ?_⟩
  obtain ⟨t1, ht1, h1, -, h3, h4⟩ := leg2 hα hβ hW (haT.trans hTt) hu.le (hL.trans_le hv)
  exact ⟨t1, hTt.trans ht1.le, h1, by linarith [hb _ _ hv (by linarith) h4]⟩

include hα hβ in
lemma S34 (M : ℝ) : ∃ L, 0 < L ∧ ∀ {W : ℝ → ℝ × ℝ} {a T : ℝ}, LVPath α β W a → a ≤ T →
    Ax3 W T L → Ax4 W T M := by
  obtain ⟨L, hL, hb⟩ := big_of_bound E2_mono (E2_pos one_pos) (clo_pos hα hβ) (chi_pos hα hβ) M
  refine ⟨L, hL, fun {W a T} hW haT ⟨t, hTt, hv, hu⟩ => ?_⟩
  obtain ⟨t1, ht1, h1, -, h3, h4⟩ := leg3 hα hβ hW (haT.trans hTt) (by linarith) hv.le
  exact ⟨t1, hTt.trans ht1.le, h1, by linarith [hb _ _ (by linarith) (by linarith) h4]⟩

include hα hβ in
lemma S41 (M : ℝ) : ∃ L, 0 < L ∧ ∀ {W : ℝ → ℝ × ℝ} {a T : ℝ}, LVPath α β W a → a ≤ T →
    Ax4 W T L → Ax1 W T M := by
  obtain ⟨L, hL, hb⟩ := big_of_bound E2_mono (E2_pos one_pos) (clo_pos hα hβ) (chi_pos hα hβ) M
  refine ⟨L, hL, fun {W a T} hW haT ⟨t, hTt, hu, hv⟩ => ?_⟩
  obtain ⟨t1, ht1, h1, -, h3, h4⟩ := leg4 hα hβ hW (haT.trans hTt) hu.ge (by linarith)
  exact ⟨t1, hTt.trans ht1.le, h1, hb _ _ (by linarith) h3 h4⟩

include hα hβ in
/-- A far point produces a far half-axis crossing. -/
lemma Ax_of_far (M : ℝ) : ∃ L, 0 < L ∧ ∀ {W : ℝ → ℝ × ℝ} {a T : ℝ}, LVPath α β W a → a ≤ T →
    ∀ t, T ≤ t → L ≤ ‖W t‖ → Ax1 W T M ∨ Ax2 W T M ∨ Ax3 W T M ∨ Ax4 W T M := by
  obtain ⟨L1, hL1, hb1⟩ := big_of_bound E1_mono (E1_pos one_pos) (clo_pos hα hβ) (chi_pos hα hβ) M
  obtain ⟨L2, hL2, hb2⟩ := big_of_bound E2_mono (E2_pos one_pos) (clo_pos hα hβ) (chi_pos hα hβ) M
  refine ⟨max (max L1 L2) (max M 1), by positivity, fun {W a T} hW haT t hTt hL => ?_⟩
  have hL1' : L1 ≤ ‖W t‖ := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hL
  have hL2' : L2 ≤ ‖W t‖ := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hL
  have hM' : M ≤ ‖W t‖ := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hL
  have h1' : 1 ≤ ‖W t‖ := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hL
  have hnorm : ‖W t‖ = max |(W t).1| |(W t).2| := norm_prod_eq _
  have hat := haT.trans hTt
  rcases lt_trichotomy (W t).2 0 with hv | hv | hv
  · rcases le_or_gt 0 (W t).1 with hu | hu
    · -- Q4
      obtain ⟨t1, ht1, h1, h2, h3, h4⟩ := leg4 hα hβ hW hat hu hv
      refine Or.inl ⟨t1, hTt.trans ht1.le, h1, ?_⟩
      rcases le_total |(W t).1| |(W t).2| with h | h
      · rw [hnorm, max_eq_right h, abs_of_neg hv] at hL2'
        exact hb2 _ _ hL2' h3 h4
      · rw [hnorm, max_eq_left h, abs_of_nonneg hu] at hM'
        linarith
    · -- Q3
      obtain ⟨t1, ht1, h1, h2, h3, h4⟩ := leg3 hα hβ hW hat hu hv.le
      refine Or.inr (Or.inr (Or.inr ⟨t1, hTt.trans ht1.le, h1, ?_⟩))
      rcases le_total |(W t).1| |(W t).2| with h | h
      · rw [hnorm, max_eq_right h, abs_of_neg hv] at hM'
        linarith
      · rw [hnorm, max_eq_left h, abs_of_neg hu] at hL2'
        linarith [hb2 _ _ hL2' (by linarith) h4]
  · rcases lt_or_gt_of_ne (show (W t).1 ≠ 0 by
        intro hu; rw [hnorm, hu, hv] at h1'; simp at h1'; linarith) with hu | hu
    · -- negative u-axis: Q3
      obtain ⟨t1, ht1, h1, h2, h3, h4⟩ := leg3 hα hβ hW hat hu hv.le
      refine Or.inr (Or.inr (Or.inr ⟨t1, hTt.trans ht1.le, h1, ?_⟩))
      rw [hnorm, hv, abs_zero, max_eq_left (abs_nonneg _), abs_of_neg hu] at hL2'
      linarith [hb2 _ _ hL2' (by linarith) h4]
    · -- positive u-axis: Q1
      obtain ⟨t1, ht1, h1, h2, h3, h4⟩ := leg1 hα hβ hW hat hu hv.ge
      refine Or.inr (Or.inl ⟨t1, hTt.trans ht1.le, h1, ?_⟩)
      rw [hnorm, hv, abs_zero, max_eq_left (abs_nonneg _), abs_of_pos hu] at hL1'
      exact hb1 _ _ hL1' h3 h4
  · rcases le_or_gt (W t).1 0 with hu | hu
    · -- Q2
      obtain ⟨t1, ht1, h1, h2, h3, h4⟩ := leg2 hα hβ hW hat hu hv
      refine Or.inr (Or.inr (Or.inl ⟨t1, hTt.trans ht1.le, h1, ?_⟩))
      rcases le_total |(W t).1| |(W t).2| with h | h
      · rw [hnorm, max_eq_right h, abs_of_pos hv] at hL1'
        linarith [hb1 _ _ hL1' (by linarith) h4]
      · rw [hnorm, max_eq_left h, abs_of_nonpos hu] at hM'
        linarith
    · -- Q1
      obtain ⟨t1, ht1, h1, h2, h3, h4⟩ := leg1 hα hβ hW hat hu hv.le
      refine Or.inr (Or.inl ⟨t1, hTt.trans ht1.le, h1, ?_⟩)
      rcases le_total |(W t).1| |(W t).2| with h | h
      · rw [hnorm, max_eq_right h, abs_of_pos hv] at hM'
        linarith
      · rw [hnorm, max_eq_left h, abs_of_pos hu] at hL1'
        exact hb1 _ _ hL1' h3 h4

end Axes

section AllAxes

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

include hα hβ in
/-- **A far point forces far crossings of all four half-axes.** -/
theorem all_axes (M : ℝ) : ∃ L, 0 < L ∧ ∀ {W : ℝ → ℝ × ℝ} {a T : ℝ}, LVPath α β W a → a ≤ T →
    (∃ t, T ≤ t ∧ L ≤ ‖W t‖) → Ax1 W T M ∧ Ax2 W T M ∧ Ax3 W T M ∧ Ax4 W T M := by
  choose L12 _ hS12 using S12 hα hβ
  choose L23 _ hS23 using S23 hα hβ
  choose L34 _ hS34 using S34 hα hβ
  choose L41 _ hS41 using S41 hα hβ
  set V1 := max (max M (L12 M)) (max (L12 (L23 M)) (L12 (L23 (L34 M))))
  set V2 := max (max M (L23 M)) (max (L23 (L34 M)) (L23 (L34 (L41 M))))
  set V3 := max (max M (L34 M)) (max (L34 (L41 M)) (L34 (L41 (L12 M))))
  set V4 := max (max M (L41 M)) (max (L41 (L12 M)) (L41 (L12 (L23 M))))
  obtain ⟨L, hL, hfar⟩ := Ax_of_far hα hβ (max (max V1 V2) (max V3 V4))
  refine ⟨L, hL, fun {W a T} hW haT ⟨t, hTt, ht⟩ => ?_⟩
  have h1 : ∀ V, V1 ≤ V → Ax1 W T V → Ax1 W T M ∧ Ax2 W T M ∧ Ax3 W T M ∧ Ax4 W T M := by
    intro V hV h
    refine ⟨Ax1_mono (le_trans (by simp [V1]) hV) h, hS12 M hW haT (Ax1_mono (le_trans
        (by simp [V1]) hV) h),
      hS23 M hW haT (hS12 _ hW haT (Ax1_mono (le_trans (by simp [V1]) hV) h)),
      hS34 M hW haT (hS23 _ hW haT (hS12 _ hW haT (Ax1_mono (le_trans (by simp [V1]) hV) h)))⟩
  have h2 : ∀ V, V2 ≤ V → Ax2 W T V → Ax1 W T M ∧ Ax2 W T M ∧ Ax3 W T M ∧ Ax4 W T M := by
    intro V hV h
    refine ⟨hS41 M hW haT (hS34 _ hW haT (hS23 _ hW haT (Ax2_mono (le_trans (by simp [V2]) hV) h))),
      Ax2_mono (le_trans (by simp [V2]) hV) h, hS23 M hW haT (Ax2_mono (le_trans (by simp [V2]) hV)
          h),
      hS34 M hW haT (hS23 _ hW haT (Ax2_mono (le_trans (by simp [V2]) hV) h))⟩
  have h3 : ∀ V, V3 ≤ V → Ax3 W T V → Ax1 W T M ∧ Ax2 W T M ∧ Ax3 W T M ∧ Ax4 W T M := by
    intro V hV h
    refine ⟨hS41 M hW haT (hS34 _ hW haT (Ax3_mono (le_trans (by simp [V3]) hV) h)),
      hS12 M hW haT (hS41 _ hW haT (hS34 _ hW haT (Ax3_mono (le_trans (by simp [V3]) hV) h))),
      Ax3_mono (le_trans (by simp [V3]) hV) h, hS34 M hW haT (Ax3_mono (le_trans (by simp [V3]) hV)
          h)⟩
  have h4 : ∀ V, V4 ≤ V → Ax4 W T V → Ax1 W T M ∧ Ax2 W T M ∧ Ax3 W T M ∧ Ax4 W T M := by
    intro V hV h
    refine ⟨hS41 M hW haT (Ax4_mono (le_trans (by simp [V4]) hV) h),
      hS12 M hW haT (hS41 _ hW haT (Ax4_mono (le_trans (by simp [V4]) hV) h)),
      hS23 M hW haT (hS12 _ hW haT (hS41 _ hW haT (Ax4_mono (le_trans (by simp [V4]) hV) h))),
      Ax4_mono (le_trans (by simp [V4]) hV) h⟩
  rcases hfar hW haT t hTt ht with h | h | h | h
  · exact h1 _ (by simp) h
  · exact h2 _ (by simp) h
  · exact h3 _ (by simp) h
  · exact h4 _ (by simp) h

end AllAxes

end P2E

section P2C

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # Part 2: controllability -/

section Pos

lemma expLaw_Ioc_pos {k : ℝ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < expLaw k (Ioc a
    b) := by
  have h1 : Ioc a b = Ioi a \ Ioi b := by
    ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Ioi, not_lt]
  rw [h1, measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet (measure_ne_top
      _ _),
    expLaw_Ioi hk ha, expLaw_Ioi hk (ha.trans hab.le)]
  rw [← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  apply ENNReal.ofReal_pos.2
  have : Real.exp (-(k * b)) < Real.exp (-(k * a)) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

/-- The reference law charges every neighbourhood of a sequence with positive entries. -/
lemma refMeasure_pos_of_mem_nhds {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) (i : Fin 2) {g : ℕ → ℝ}
    (hg : ∀ n, 0 < g n) {V : Set (ℕ → ℝ)} (hV : V ∈ 𝓝 g) : 0 < refMeasure k i V := by
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, s, hs, hIs⟩ := hV
  have hbox : ∀ n, ∃ a b, 0 ≤ a ∧ a < b ∧ Ioc a b ⊆ s n := by
    intro n
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hs n)
    refine ⟨max (g n - ε / 2) 0, g n + ε / 2, le_max_right _ _, ?_, ?_⟩
    · apply max_lt <;> linarith [hg n]
    · intro x hx
      apply hball
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor
      · have := le_max_left (g n - ε / 2) 0; linarith [hx.1]
      · linarith [hx.2]
  choose a b ha hab hsub using hbox
  calc 0 < ∏ n ∈ I, expLaw (k (st i n)) (Ioc (a n) (b n)) := by
        rw [CanonicallyOrderedAdd.prod_pos]
        intro n _; exact expLaw_Ioc_pos (hk _) (ha n) (hab n)
    _ = refMeasure k i (Set.pi (↑I) fun n => Ioc (a n) (b n)) := by
        unfold refMeasure
        exact (Measure.infinitePi_pi (μ := fun n => expLaw (k (st i n)))
          (fun n _ => measurableSet_Ioc)).symm
    _ ≤ refMeasure k i V := measure_mono (fun x hx => hIs (fun n hn => hsub n (hx n hn)))

end Pos

section Flow

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)

include hα hβ in
lemma lvPath_flow (j : Fin 2) (z : ℝ × ℝ) : LVPath α β (fun t => nfl hα hβ j t z) 0 where
  cont := ((continuous_gflow _).comp (continuous_id.prodMk continuous_const)).continuousOn
  deriv _ := ⟨∅, fun _ ht _ _ => ⟨j, hasDerivAt_gflow _ z ht⟩⟩

include hα hβ in
/-- A single flow reaches the `u`-axis. -/
lemma reach_u_axis (j : Fin 2) {z : ℝ × ℝ} (hz : z ≠ 0) : ∃ s, 0 < s ∧ (nfl hα hβ j s z).2 = 0 := by
  have hW := lvPath_flow hα hβ j z
  have h0 : nfl hα hβ j 0 z = z := gflow_zero _ z
  rcases lt_trichotomy z.2 0 with hv | hv | hv
  · rcases le_or_gt 0 z.1 with hu | hu
    · obtain ⟨t1, ht1, h1, -⟩ := leg4 hα hβ hW le_rfl (by rw [h0]; exact hu) (by rw [h0]; exact hv)
      exact ⟨t1, ht1, h1⟩
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg3 hα hβ hW le_rfl (by rw [h0]; exact hu)
        (by rw [h0]; exact hv.le)
      obtain ⟨t2, ht2, h2, -⟩ := leg4 hα hβ hW ht1.le (by rw [h1]) h3
      exact ⟨t2, ht1.trans ht2, h2⟩
  · rcases lt_or_gt_of_ne (show z.1 ≠ 0 from fun h => hz (Prod.ext h hv)) with hu | hu
    · -- start on the negative `u`-axis: go once around via legs 3, 4, 1, 2
      obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg3 hα hβ hW le_rfl (by rw [h0]; exact hu) (by rw [h0, hv])
      obtain ⟨t2, ht2, h2, -⟩ := leg4 hα hβ hW ht1.le (by rw [h1]) h3
      exact ⟨t2, ht1.trans ht2, h2⟩
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg1 hα hβ hW le_rfl (by rw [h0]; exact hu) (by rw [h0, hv])
      obtain ⟨t2, ht2, h2, -⟩ := leg2 hα hβ hW ht1.le (by rw [h1]) h3
      exact ⟨t2, ht1.trans ht2, h2⟩
  · rcases le_or_gt z.1 0 with hu | hu
    · obtain ⟨t1, ht1, h1, -⟩ := leg2 hα hβ hW le_rfl (by rw [h0]; exact hu) (by rw [h0]; exact hv)
      exact ⟨t1, ht1, h1⟩
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg1 hα hβ hW le_rfl (by rw [h0]; exact hu)
        (by rw [h0]; exact hv.le)
      obtain ⟨t2, ht2, h2, -⟩ := leg2 hα hβ hW ht1.le (by rw [h1]) h3
      exact ⟨t2, ht1.trans ht2, h2⟩

include hα hβ in
/-- A single flow reaches the `v`-axis. -/
lemma reach_v_axis (j : Fin 2) {z : ℝ × ℝ} (hz : z ≠ 0) : ∃ s, 0 < s ∧ (nfl hα hβ j s z).1 = 0 := by
  have hW := lvPath_flow hα hβ j z
  have h0 : nfl hα hβ j 0 z = z := gflow_zero _ z
  rcases lt_trichotomy z.1 0 with hu | hu | hu
  · rcases le_or_gt z.2 0 with hv | hv
    · obtain ⟨t1, ht1, h1, -⟩ := leg3 hα hβ hW le_rfl (by rw [h0]; exact hu) (by rw [h0]; exact hv)
      exact ⟨t1, ht1, h1⟩
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg2 hα hβ hW le_rfl (by rw [h0]; exact hu.le)
        (by rw [h0]; exact hv)
      obtain ⟨t2, ht2, h2, -⟩ := leg3 hα hβ hW ht1.le h3 (by rw [h1])
      exact ⟨t2, ht1.trans ht2, h2⟩
  · rcases lt_or_gt_of_ne (show z.2 ≠ 0 from fun h => hz (Prod.ext hu h)) with hv | hv
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg4 hα hβ hW le_rfl (by rw [h0, hu]) (by rw [h0]; exact hv)
      obtain ⟨t2, ht2, h2, -⟩ := leg1 hα hβ hW ht1.le h3 (by rw [h1])
      exact ⟨t2, ht1.trans ht2, h2⟩
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg2 hα hβ hW le_rfl (by rw [h0, hu]) (by rw [h0]; exact hv)
      obtain ⟨t2, ht2, h2, -⟩ := leg3 hα hβ hW ht1.le h3 (by rw [h1])
      exact ⟨t2, ht1.trans ht2, h2⟩
  · rcases le_or_gt 0 z.2 with hv | hv
    · obtain ⟨t1, ht1, h1, -⟩ := leg1 hα hβ hW le_rfl (by rw [h0]; exact hu) (by rw [h0]; exact hv)
      exact ⟨t1, ht1, h1⟩
    · obtain ⟨t1, ht1, h1, -, h3, -⟩ := leg4 hα hβ hW le_rfl (by rw [h0]; exact hu.le)
        (by rw [h0]; exact hv)
      obtain ⟨t2, ht2, h2, -⟩ := leg1 hα hβ hW ht1.le h3 (by rw [h1])
      exact ⟨t2, ht1.trans ht2, h2⟩

end Flow

section Pump

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (i : Fin 2)

/-- Cycle ratio of the first integral for switching at the axes. -/
noncomputable def rhoA (α β : Fin 2 → ℝ) (i : Fin 2) : ℝ := (α i * β (i + 1)) / (α (i + 1) * β i)

/-- The pumping factor. -/
noncomputable def rplus (α β : Fin 2 → ℝ) (i : Fin 2) : ℝ := max (rhoA α β i) (rhoA α β i)⁻¹

lemma st_one (i : Fin 2) : st i 1 = i + 1 := by rw [st_succ, st_zero]

lemma lvG_on_u_axis {a b : ℝ} {z : ℝ × ℝ} (hz : z.2 = 0) : lvG a b z = b * phi z.1 := by
  simp [lvG, hz, phi]

lemma lvG_on_v_axis {a b : ℝ} {z : ℝ × ℝ} (hz : z.1 = 0) : lvG a b z = a * phi z.2 := by
  simp [lvG, hz, phi]

include hα hβ in
lemma cycle_pump {z : ℝ × ℝ} (hz : z ≠ 0) : ∃ s0 s1 : ℝ, 0 < s0 ∧ 0 < s1 ∧
    lvG (α i) (β i) (nfl hα hβ (i + 1) s1 (nfl hα hβ i s0 z)) = rplus α β i * lvG (α i) (β i) z :=
        by
  have hai := hα i; have hbi := hβ i; have hai' := hα (i + 1); have hbi' := hβ (i + 1)
  have hne : ∀ j s, nfl hα hβ j s z ≠ 0 := by
    intro j s h0
    have h1 := gflow_lvG hα hβ j s z
    rw [h0] at h1
    have : lvG (α j) (β j) 0 = 0 := by simp [lvG, phi]
    rw [this] at h1
    exact (lvG_pos hα hβ j hz).ne' h1.symm
  rcases le_total (rhoA α β i)⁻¹ (rhoA α β i) with hr | hr
  · -- `u`-axis first
    obtain ⟨s0, hs0, h0⟩ := reach_u_axis hα hβ i hz
    set z1 := nfl hα hβ i s0 z
    have hz1 : z1 ≠ 0 := hne i s0
    obtain ⟨s1, hs1, h1⟩ := reach_v_axis hα hβ (i + 1) hz1
    refine ⟨s0, s1, hs0, hs1, ?_⟩
    set z2 := nfl hα hβ (i + 1) s1 z1
    have e1 : lvG (α i) (β i) z2 = α i / α (i + 1) * lvG (α (i + 1)) (β (i + 1)) z2 := by
      rw [lvG_on_v_axis h1, lvG_on_v_axis h1]; field_simp
    have e2 : lvG (α (i + 1)) (β (i + 1)) z2 = lvG (α (i + 1)) (β (i + 1)) z1 := gflow_lvG hα hβ _ _
        _
    have e3 : lvG (α (i + 1)) (β (i + 1)) z1 = β (i + 1) / β i * lvG (α i) (β i) z1 := by
      rw [lvG_on_u_axis h0, lvG_on_u_axis h0]; field_simp
    have e4 : lvG (α i) (β i) z1 = lvG (α i) (β i) z := gflow_lvG hα hβ _ _ _
    rw [e1, e2, e3, e4, rplus, max_eq_left hr, rhoA]
    field_simp
  · -- `v`-axis first
    obtain ⟨s0, hs0, h0⟩ := reach_v_axis hα hβ i hz
    set z1 := nfl hα hβ i s0 z
    have hz1 : z1 ≠ 0 := hne i s0
    obtain ⟨s1, hs1, h1⟩ := reach_u_axis hα hβ (i + 1) hz1
    refine ⟨s0, s1, hs0, hs1, ?_⟩
    set z2 := nfl hα hβ (i + 1) s1 z1
    have e1 : lvG (α i) (β i) z2 = β i / β (i + 1) * lvG (α (i + 1)) (β (i + 1)) z2 := by
      rw [lvG_on_u_axis h1, lvG_on_u_axis h1]; field_simp
    have e2 : lvG (α (i + 1)) (β (i + 1)) z2 = lvG (α (i + 1)) (β (i + 1)) z1 := gflow_lvG hα hβ _ _
        _
    have e3 : lvG (α (i + 1)) (β (i + 1)) z1 = α (i + 1) / α i * lvG (α i) (β i) z1 := by
      rw [lvG_on_v_axis h0, lvG_on_v_axis h0]; field_simp
    have e4 : lvG (α i) (β i) z1 = lvG (α i) (β i) z := gflow_lvG hα hβ _ _ _
    rw [e1, e2, e3, e4, rplus, max_eq_right hr, rhoA]
    field_simp

include hα hβ in
lemma rplus_gt_one (hs1 : sR α β i ≠ 1) : 1 < rplus α β i := by
  have hρ : 0 < rhoA α β i := by
    unfold rhoA; have := hα i; have := hβ i; have := hα (i + 1); have := hβ (i + 1); positivity
  have hne : rhoA α β i ≠ 1 := by
    intro h
    apply hs1
    have hs := sR_pos hα hβ i
    have : sR α β i ^ 2 = rhoA α β i := by
      unfold sR rhoA
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (hα i).le, Real.sq_sqrt (hβ (i + 1)).le,
        Real.sq_sqrt (hβ i).le, Real.sq_sqrt (hα (i + 1)).le]
      ring
    rw [h] at this
    nlinarith [sq_nonneg (sR α β i - 1)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_max_of_lt_right (one_lt_inv₀ hρ |>.2 h)
  · exact lt_max_of_lt_left h

lemma zpos_two (fl : Fin 2 → ℝ → ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) (g : ℕ → ℝ) :
    zpos fl z i g 2 = fl (i + 1) (g 1) (fl i (g 0) z) := by
  simp [zpos, st_one]

include hα hβ in
/-- **Pumping.** -/
lemma pump : ∀ (N' : ℕ) (z : ℝ × ℝ), z ≠ 0 → ∃ g : ℕ → ℝ, (∀ n, 0 < g n) ∧
    rplus α β i ^ N' * lvG (α i) (β i) z ≤ lvG (α i) (β i) (zpos (nfl hα hβ) z i g (2 * N'))
  | 0, z, _ => ⟨fun _ => 1, fun _ => one_pos, by simp [zpos]⟩
  | N' + 1, z, hz => by
    obtain ⟨s0, s1, hs0, hs1, he⟩ := cycle_pump hα hβ i hz
    set z' := nfl hα hβ (i + 1) s1 (nfl hα hβ i s0 z)
    have hz' : z' ≠ 0 := by
      intro h0
      have := lvG_pos hα hβ i hz
      have hr : 0 < rplus α β i := lt_of_lt_of_le zero_lt_one (by
        unfold rplus; rcases le_total (rhoA α β i) 1 with h | h
        · exact le_max_of_le_right (by
            have hρ : 0 < rhoA α β i := by
              unfold rhoA; have := hα i; have := hβ i; have := hα (i + 1); have := hβ (i + 1);
                  positivity
            exact one_le_inv₀ hρ |>.2 h)
        · exact le_max_of_le_left h)
      rw [h0] at he
      have h00 : lvG (α i) (β i) 0 = 0 := by simp [lvG, phi]
      rw [h00] at he
      nlinarith
    obtain ⟨g', hg'0, hg'⟩ := pump N' z' hz'
    refine ⟨cons s0 (cons s1 g'), ?_, ?_⟩
    · intro n
      rcases n with _ | _ | n
      · simpa using hs0
      · simpa using hs1
      · simpa using hg'0 n
    · have h2 : zpos (nfl hα hβ) z i (cons s0 (cons s1 g')) 2 = z' := by
        rw [zpos_two]; simp [z']
      have hsh : shiftSeq (cons s0 (cons s1 g')) 2 = g' := by
        funext n; simp [shiftSeq, show 2 + n = n + 1 + 1 by omega]
      have hst2 : st i 2 = i := st_two_mul i 1
      rw [show 2 * (N' + 1) = 2 + 2 * N' by ring, zpos_add, h2, hsh, hst2]
      calc rplus α β i ^ (N' + 1) * lvG (α i) (β i) z
          = rplus α β i ^ N' * lvG (α i) (β i) z' := by rw [he, pow_succ]; ring
        _ ≤ _ := hg'

end Pump

section Uniform

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (i : Fin 2)

lemma continuous_zpos_nfl₂ (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℕ → ℝ) => zpos (nfl hα hβ) p.1 i p.2 n := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    have hc : Continuous fun q : ℝ × (ℝ × ℝ) => nfl hα hβ (st i n) q.1 q.2 :=
      continuous_gflow (goodField_lv (hα (st i n)) (hβ (st i n)))
    have := hc.comp (((continuous_apply n).comp continuous_snd).prodMk ih)
    exact this

include hα hβ in
/-- **Uniform success probability on a compact set.** -/
theorem uniform_success {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hK0 : ∀ z ∈ K, z ≠ 0) (N' : ℕ) (thr : ℝ)
    (hthr : ∀ z ∈ K, thr < rplus α β i ^ N' * lvG (α i) (β i) z) :
    ∃ q : ℝ≥0∞, 0 < q ∧ ∀ z ∈ K,
      q ≤ refMeasure k i {g | thr < lvG (α i) (β i) (zpos (nfl hα hβ) z i g (2 * N'))} := by
  set F : (ℝ × ℝ) × (ℕ → ℝ) → ℝ := fun p => lvG (α i) (β i) (zpos (nfl hα hβ) p.1 i p.2 (2 * N'))
  have hF : Continuous F :=
    (goodField_lv (hα i) (hβ i)).hG.continuous.comp (continuous_zpos_nfl₂ hα hβ i (2 * N'))
  have hloc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∃ q : ℝ≥0∞, 0 < q ∧ ∀ z' ∈ U,
      q ≤ refMeasure k i {g | thr < F (z', g)} := by
    intro z hz
    obtain ⟨g, hg0, hg⟩ := pump hα hβ i N' z (hK0 z hz)
    have hmem : {p | thr < F p} ∈ 𝓝 (z, g) :=
      (isOpen_lt continuous_const hF).mem_nhds (lt_of_lt_of_le (hthr z hz) hg)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := hmem
    refine ⟨U, hU, refMeasure k i V, refMeasure_pos_of_mem_nhds hk i hg0 hV, fun z' hz' => ?_⟩
    exact measure_mono (fun g' hg' => hUV ⟨hz', hg'⟩)
  choose U hU qf hqf hUq using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  by_cases htn : t.Nonempty
  · refine ⟨t.inf' htn (fun x => qf x x.2), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro x _; exact hqf x x.2
    · intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht hz)
      exact (Finset.inf'_le _ hx).trans (hUq x x.2 z hzx)
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (ht hz)
    exact absurd ⟨x, hx⟩ htn

end Uniform

end P2C

section P2U

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # Part 2: recurrence to moderate energies -/

section Visits

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {k : Fin 2 → ℝ} (i : Fin 2)
  (N : ℕ) (c η0 : ℝ)

lemma iInter_Aset_null {w : ℝ × ℝ} (hfin : ∫⁻ h, gbound hα hβ i N c η0 w h ∂refMeasure k i ≠ ⊤) :
    refMeasure k i (⋂ m, Aset hα hβ i N η0 w m) = 0 := by
  have hm : MeasurableSet (⋂ m, Aset hα hβ i N η0 w m) :=
    MeasurableSet.iInter (measurableSet_Aset hα hβ i N η0 w)
  have hle : ∫⁻ h, (⋂ m, Aset hα hβ i N η0 w m).indicator (fun _ => (⊤ : ℝ≥0∞)) h ∂refMeasure k i ≤
      ∫⁻ h, gbound hα hβ i N c η0 w h ∂refMeasure k i :=
    lintegral_mono (fun h => le_add_self)
  rw [lintegral_indicator hm, setLIntegral_const] at hle
  by_contra hne
  exact hfin (top_unique (by rw [ENNReal.top_mul hne] at hle; exact hle))

lemma Zb_add (w : ℝ × ℝ) (m0 l : ℕ) (h : ℕ → ℝ) :
    Zb hα hβ i N w (m0 + l) h = Zb hα hβ i N (Zb hα hβ i N w m0 h) l (shiftSeq h (2 * N * m0)) := by
  unfold Zb
  rw [show 2 * N * (m0 + l) = 2 * N * m0 + 2 * N * l by ring, zpos_add,
    show 2 * N * m0 = 2 * (N * m0) by ring, st_two_mul]

/-- Indicator that all block energies stay below `η0`. -/
noncomputable def lowInd (z : ℝ × ℝ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  (⋂ l, {g : ℕ → ℝ | lvG (α i) (β i) (Zb hα hβ i N z l g) ≤ η0}).indicator 1 g

lemma measurable_lowInd : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => lowInd hα hβ i N η0 p.1 p.2 := by
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  have hS : MeasurableSet {p : (ℝ × ℝ) × (ℕ → ℝ) | ∀ l, lvG (α i) (β i) (Zb hα hβ i N p.1 l p.2) ≤
      η0} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le (hc.measurable.comp (measurable_zpos_nfl₂ hα hβ i _)) measurable_const
  have : (fun p : (ℝ × ℝ) × (ℕ → ℝ) => lowInd hα hβ i N η0 p.1 p.2) =
      {p : (ℝ × ℝ) × (ℕ → ℝ) | ∀ l, lvG (α i) (β i) (Zb hα hβ i N p.1 l p.2) ≤ η0}.indicator 1 := by
    funext p
    unfold lowInd
    by_cases hp : ∀ l, lvG (α i) (β i) (Zb hα hβ i N p.1 l p.2) ≤ η0
    · rw [Set.indicator_of_mem (show p.2 ∈ ⋂ l, {g : ℕ → ℝ | lvG (α i) (β i) (Zb hα hβ i N p.1 l g)
        ≤ η0}
        from Set.mem_iInter.2 hp), Set.indicator_of_mem (show p ∈ {p : (ℝ × ℝ) × (ℕ → ℝ) |
          ∀ l, lvG (α i) (β i) (Zb hα hβ i N p.1 l p.2) ≤ η0} from hp)]
      rfl
    · rw [Set.indicator_of_notMem (show p.2 ∉ ⋂ l, {g : ℕ → ℝ | lvG (α i) (β i) (Zb hα hβ i N p.1 l
        g) ≤ η0}
        from fun h => hp (Set.mem_iInter.1 h)), Set.indicator_of_notMem (show p ∉ {p : (ℝ × ℝ) × (ℕ
            → ℝ) |
          ∀ l, lvG (α i) (β i) (Zb hα hβ i N p.1 l p.2) ≤ η0} from hp)]
  rw [this]
  exact measurable_one.indicator hS

lemma lintegral_lowInd {z : ℝ × ℝ} (hfin : ∫⁻ h, gbound hα hβ i N c η0 z h ∂refMeasure k i ≠ ⊤) :
    ∫⁻ g, lowInd hα hβ i N η0 z g ∂refMeasure k i = 0 := by
  have hm : MeasurableSet (⋂ l, {g : ℕ → ℝ | lvG (α i) (β i) (Zb hα hβ i N z l g) ≤ η0}) := by
    have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
    exact MeasurableSet.iInter fun l =>
      measurableSet_le (hc.measurable.comp (measurable_Zb hα hβ i N z l)) measurable_const
  unfold lowInd
  rw [lintegral_indicator_one hm]
  have : (⋂ l, {g : ℕ → ℝ | lvG (α i) (β i) (Zb hα hβ i N z l g) ≤ η0}) = ⋂ m, Aset hα hβ i N η0 z
      m := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Aset]
    exact ⟨fun H m l _ => H l, fun H l => H l l le_rfl⟩
  rw [this]
  exact iInter_Aset_null hα hβ i N c η0 hfin

attribute [local irreducible] Zb lowInd in
/-- **Infinitely many block times with moderate energy.** -/
theorem inf_visits (_hk : ∀ j, 0 < k j)
    (hfin : ∀ w : ℝ × ℝ, w ≠ 0 → ∫⁻ h, gbound hα hβ i N c η0 w h ∂refMeasure k i ≠ ⊤)
    {w : ℝ × ℝ} (hw : w ≠ 0) :
    ∀ᵐ h ∂refMeasure k i, ∀ m0, ∃ m, m0 ≤ m ∧ η0 < lvG (α i) (β i) (Zb hα hβ i N w m h) := by
  have hnull : ∀ m0, refMeasure k i {h | ∀ m, m0 ≤ m → lvG (α i) (β i) (Zb hα hβ i N w m h) ≤ η0} =
      0 := by
    intro m0
    have hpair : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
        ((Zb hα hβ i N w m0 p.1, p.2) : (ℝ × ℝ) × (ℕ → ℝ)) :=
      ((measurable_Zb hα hβ i N w m0).comp measurable_fst).prodMk measurable_snd
    have hGm := (measurable_lowInd hα hβ i N η0).comp hpair
    have hdep : ∀ h h' g, (∀ n < 2 * N * m0, h n = h' n) →
        lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) g = lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h')
            g := by
      intro h h' g hh; rw [Zb_dep hα hβ i N w m0 hh]
    have hpt : ∀ h, h ∈ {h | ∀ m, m0 ≤ m → lvG (α i) (β i) (Zb hα hβ i N w m h) ≤ η0} →
        1 ≤ lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) (shiftSeq h (2 * N * m0)) := by
      intro h hh
      unfold lowInd
      rw [Set.indicator_of_mem]
      · exact le_rfl
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro l
        rw [← Zb_add]
        exact hh (m0 + l) (Nat.le_add_right _ _)
    have hst : st i (2 * N * m0) = i := by rw [show 2 * N * m0 = 2 * (N * m0) by ring, st_two_mul]
    have hmeas : Measurable fun h => lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) (shiftSeq h (2 * N *
        m0)) :=
      hGm.comp (measurable_id.prodMk (measurable_shiftSeq _))
    apply le_antisymm _ zero_le
    calc refMeasure k i {h | ∀ m, m0 ≤ m → lvG (α i) (β i) (Zb hα hβ i N w m h) ≤ η0}
        ≤ refMeasure k i {h | 1 ≤ lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) (shiftSeq h (2 * N *
            m0))} :=
          measure_mono hpt
      _ = 1 * refMeasure k i {h | 1 ≤ lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h)
            (shiftSeq h (2 * N * m0))} := (one_mul _).symm
      _ ≤ ∫⁻ h, lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) (shiftSeq h (2 * N * m0)) ∂refMeasure k
          i :=
          mul_meas_ge_le_lintegral₀ hmeas.aemeasurable 1
      _ = ∫⁻ h, ∫⁻ g, lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) g ∂refMeasure k (st i (2 * N * m0))
            ∂refMeasure k i :=
          lintegral_shift k _ i (fun h g => lowInd hα hβ i N η0 (Zb hα hβ i N w m0 h) g) hGm hdep
      _ = 0 := by
          rw [hst]
          apply lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun h => ?_)
          exact lintegral_lowInd hα hβ i N c η0 (hfin _ (Zb_ne_zero hα hβ i N w hw m0 h))
  have hU : refMeasure k i (⋃ m0, {h | ∀ m, m0 ≤ m → lvG (α i) (β i) (Zb hα hβ i N w m h) ≤ η0}) =
      0 :=
    measure_iUnion_null hnull
  have hsub : {h | ¬ ∀ m0, ∃ m, m0 ≤ m ∧ η0 < lvG (α i) (β i) (Zb hα hβ i N w m h)} ⊆
      ⋃ m0, {h | ∀ m, m0 ≤ m → lvG (α i) (β i) (Zb hα hβ i N w m h) ≤ η0} := by
    intro h hh
    have hh' : ¬ ∀ m0, ∃ m, m0 ≤ m ∧ η0 < lvG (α i) (β i) (Zb hα hβ i N w m h) := hh
    push Not at hh'
    obtain ⟨m0, hm0⟩ := hh'
    exact Set.mem_iUnion.2 ⟨m0, hm0⟩
  exact ae_iff.2 (measure_mono_null hsub hU)

end Visits

end P2U

section P2T

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
/-! # Part 2: trials at moderate energies -/

section Trials

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (k : Fin 2 → ℝ) (i : Fin 2)
  (N : ℕ) (w : ℝ × ℝ) (η0 thr L : ℝ) (K1 r : ℕ) (a : ℝ≥0∞)

lemma measurable_Zb₂ (l : ℕ) : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => Zb hα hβ i N p.1 l p.2 :=
  measurable_zpos_nfl₂ hα hβ i _

/-- One trial factor. -/
noncomputable def tf (w' : ℕ) (h : ℕ → ℝ) : ℝ≥0∞ :=
  if thr < lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w' + K1) h) then 0
  else if η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w') h) ∧ ‖Zb hα hβ i N w (r + K1 * w') h‖ ≤
      L
    then a else 1

/-- The trial product. -/
noncomputable def tY (n : ℕ) (h : ℕ → ℝ) : ℝ≥0∞ := ∏ w' ∈ Finset.range n, tf hα hβ i N w η0 thr L K1
    r a w' h

lemma measurable_tf (w' : ℕ) : Measurable (tf hα hβ i N w η0 thr L K1 r a w') := by
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  unfold tf
  refine Measurable.ite (measurableSet_lt measurable_const
    (hc.measurable.comp (measurable_Zb hα hβ i N w _))) measurable_const
    (Measurable.ite ((measurableSet_le measurable_const (hc.measurable.comp (measurable_Zb hα hβ i N
        w _))).inter
      (measurableSet_le (measurable_norm.comp (measurable_Zb hα hβ i N w _)) measurable_const))
      measurable_const measurable_const)

lemma measurable_tY (n : ℕ) : Measurable (tY hα hβ i N w η0 thr L K1 r a n) := by
  unfold tY
  exact Finset.measurable_prod _ (fun w' _ => measurable_tf hα hβ i N w η0 thr L K1 r a w')

lemma tf_dep {w' M : ℕ} (hM : r + K1 * w' + K1 ≤ M) {h h' : ℕ → ℝ} (hh : ∀ n < 2 * N * M, h n = h'
    n) :
    tf hα hβ i N w η0 thr L K1 r a w' h = tf hα hβ i N w η0 thr L K1 r a w' h' := by
  have h1 : Zb hα hβ i N w (r + K1 * w' + K1) h = Zb hα hβ i N w (r + K1 * w' + K1) h' :=
    Zb_dep hα hβ i N w _ (fun n hn => hh n (lt_of_lt_of_le hn (by nlinarith)))
  have h2 : Zb hα hβ i N w (r + K1 * w') h = Zb hα hβ i N w (r + K1 * w') h' :=
    Zb_dep hα hβ i N w _ (fun n hn => hh n (lt_of_lt_of_le hn (by nlinarith)))
  unfold tf; rw [h1, h2]

lemma tY_dep (n : ℕ) {h h' : ℕ → ℝ} (hh : ∀ m < 2 * N * (r + K1 * n), h m = h' m) :
    tY hα hβ i N w η0 thr L K1 r a n h = tY hα hβ i N w η0 thr L K1 r a n h' := by
  unfold tY
  refine Finset.prod_congr rfl (fun w' hw' => tf_dep hα hβ i N w η0 thr L K1 r a ?_ hh)
  have := Finset.mem_range.1 hw'
  nlinarith

/-- **The trial supermartingale.** -/
theorem lintegral_tY_le (_hk : ∀ j, 0 < k j) {q : ℝ≥0∞} (haq : a * (1 - q) ≤ 1) (_ha1 : 1 ≤ a)
    (hsucc : ∀ z : ℝ × ℝ, η0 ≤ lvG (α i) (β i) z → ‖z‖ ≤ L →
      q ≤ refMeasure k i {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)}) :
    ∀ n, ∫⁻ h, tY hα hβ i N w η0 thr L K1 r a n h ∂refMeasure k i ≤ 1 := by
  have hc : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  intro n
  induction n with
  | zero => simp [tY]
  | succ n ih =>
    set M := 2 * N * (r + K1 * n)
    set vis : (ℕ → ℝ) → ℝ≥0∞ := fun h =>
      if η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * n) h) ∧ ‖Zb hα hβ i N w (r + K1 * n) h‖ ≤ L
      then a else 1
    set G0 : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞ := fun h g =>
      tY hα hβ i N w η0 thr L K1 r a n h * vis h *
        (if thr < lvG (α i) (β i) (Zb hα hβ i N (Zb hα hβ i N w (r + K1 * n) h) K1 g) then 0 else 1)
    have hvis_m : Measurable vis :=
      Measurable.ite ((measurableSet_le measurable_const (hc.measurable.comp (measurable_Zb hα hβ i
          N w _))).inter
        (measurableSet_le (measurable_norm.comp (measurable_Zb hα hβ i N w _)) measurable_const))
        measurable_const measurable_const
    have heq : ∀ h, tY hα hβ i N w η0 thr L K1 r a (n + 1) h = G0 h (shiftSeq h M) := by
      intro h
      simp only [tY, Finset.prod_range_succ, G0]
      rw [mul_assoc]
      congr 1
      simp only [tf, vis]
      rw [show r + K1 * n + K1 = (r + K1 * n) + K1 by ring, Zb_add]
      split_ifs <;> simp
    have hGm : Measurable (Function.uncurry G0) := by
      have h1 : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
          ((Zb hα hβ i N w (r + K1 * n) p.1, p.2) : (ℝ × ℝ) × (ℕ → ℝ)) :=
        ((measurable_Zb hα hβ i N w _).comp measurable_fst).prodMk measurable_snd
      have h2 := (hc.measurable.comp (measurable_Zb₂ hα hβ i N K1)).comp h1
      have h3 : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) |
          thr < lvG (α i) (β i) (Zb hα hβ i N (Zb hα hβ i N w (r + K1 * n) p.1) K1 p.2)} :=
        measurableSet_lt measurable_const h2
      exact (((measurable_tY hα hβ i N w η0 thr L K1 r a n).comp measurable_fst).mul
        (hvis_m.comp measurable_fst)).mul (Measurable.ite h3 measurable_const measurable_const)
    have hdep : ∀ h h' g, (∀ m < M, h m = h' m) → G0 h g = G0 h' g := by
      intro h h' g hh
      have h1 := tY_dep hα hβ i N w η0 thr L K1 r a n hh
      have h2 : Zb hα hβ i N w (r + K1 * n) h = Zb hα hβ i N w (r + K1 * n) h' := Zb_dep hα hβ i N w
          _ hh
      simp only [G0, vis, h1, h2]
    have hst : st i M = i := by rw [show M = 2 * (N * (r + K1 * n)) by ring, st_two_mul]
    calc ∫⁻ h, tY hα hβ i N w η0 thr L K1 r a (n + 1) h ∂refMeasure k i
        = ∫⁻ h, G0 h (shiftSeq h M) ∂refMeasure k i := by simp_rw [heq]
      _ = ∫⁻ h, ∫⁻ g, G0 h g ∂refMeasure k (st i M) ∂refMeasure k i := lintegral_shift k M i G0 hGm
          hdep
      _ ≤ ∫⁻ h, tY hα hβ i N w η0 thr L K1 r a n h ∂refMeasure k i := by
          rw [hst]
          apply lintegral_mono
          intro h
          simp only [G0]
          set z := Zb hα hβ i N w (r + K1 * n) h
          have hmf : Measurable fun g : ℕ → ℝ =>
              (if thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g) then (0 : ℝ≥0∞) else 1) :=
            Measurable.ite (measurableSet_lt measurable_const
              (hc.measurable.comp (measurable_Zb hα hβ i N z K1))) measurable_const measurable_const
          rw [lintegral_const_mul _ hmf]
          · rw [mul_assoc]
            conv_rhs => rw [← mul_one (tY hα hβ i N w η0 thr L K1 r a n h)]
            gcongr
            -- `vis h * P(fail) ≤ 1`
            have hfail : ∫⁻ g, (if thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g) then (0 : ℝ≥0∞) else
                1)
                ∂refMeasure k i = 1 - refMeasure k i {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1
                    g)} := by
              have hS : MeasurableSet {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)} :=
                measurableSet_lt measurable_const (hc.measurable.comp (measurable_Zb hα hβ i N z
                    K1))
              have : (fun g : ℕ → ℝ => (if thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g) then (0 :
                  ℝ≥0∞) else 1)) =
                  {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)}ᶜ.indicator 1 := by
                funext g; by_cases hg : thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)
                · simp [hg]
                · simp [hg]
              rw [this, lintegral_indicator_one hS.compl, measure_compl hS (measure_ne_top _ _),
                  measure_univ]
            rw [hfail]
            simp only [vis]
            split_ifs with hv
            · calc a * (1 - refMeasure k i {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)})
                  ≤ a * (1 - q) := by gcongr; exact hsucc z hv.1 hv.2
                _ ≤ 1 := haq
            · rw [one_mul]; exact tsub_le_self
      _ ≤ 1 := ih

end Trials

section TrialsNull

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (k : Fin 2 → ℝ) (i : Fin 2)
  (N : ℕ) (w : ℝ × ℝ) (η0 thr L : ℝ) (K1 r : ℕ)

lemma Zb_eq_zpos (z : ℝ × ℝ) (m : ℕ) (h : ℕ → ℝ) :
    Zb hα hβ i N z m h = zpos (nfl hα hβ) z i h (2 * N * m) := rfl

/-- **Bounded paths cannot visit a residue class infinitely often.** -/
theorem trials_null (hk : ∀ j, 0 < k j) {a' : ℝ} (ha' : 1 < a') {q : ℝ≥0∞}
    (haq : ENNReal.ofReal a' * (1 - q) ≤ 1)
    (hsucc : ∀ z : ℝ × ℝ, η0 ≤ lvG (α i) (β i) z → ‖z‖ ≤ L →
      q ≤ refMeasure k i {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)})
    (hthr : ∀ z : ℝ × ℝ, ‖z‖ ≤ L → lvG (α i) (β i) z ≤ thr) :
    refMeasure k i {h | (∀ n, ‖zpos (nfl hα hβ) w i h n‖ ≤ L) ∧
      ∀ w0, ∃ w', w0 ≤ w' ∧ η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w') h)} = 0 := by
  set a := ENNReal.ofReal a'
  have ha1 : 1 ≤ a := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha'.le
  have hint := lintegral_tY_le hα hβ k i N w η0 thr L K1 r a hk haq ha1 hsucc
  set Y := fun n => tY hα hβ i N w η0 thr L K1 r a n
  have hYm : ∀ n, Measurable (Y n) := fun n => measurable_tY hα hβ i N w η0 thr L K1 r a n
  have hlim_m : Measurable fun h => liminf (fun n => Y n h) atTop := Measurable.liminf hYm
  have hfat : ∫⁻ h, liminf (fun n => Y n h) atTop ∂refMeasure k i ≤ 1 := by
    calc _ ≤ liminf (fun n => ∫⁻ h, Y n h ∂refMeasure k i) atTop := lintegral_liminf_le hYm
      _ ≤ 1 := by
          apply liminf_le_of_le (by isBoundedDefault)
          intro b hb
          obtain ⟨n, hn⟩ := (hb.and_frequently (Filter.Eventually.frequently
            (Filter.Eventually.of_forall (fun n => hint n)))).exists
          exact hn.1.trans hn.2
  have hfin : ∀ᵐ h ∂refMeasure k i, liminf (fun n => Y n h) atTop < ⊤ :=
    ae_lt_top hlim_m (ne_top_of_le_ne_top ENNReal.one_ne_top hfat)
  rw [ae_iff] at hfin
  refine measure_mono_null (fun h hh => ?_) hfin
  obtain ⟨hB, hvis⟩ := hh
  simp only [Set.mem_ofPred_eq, not_lt, top_le_iff]
  -- on the event, every factor is `a` or `1`
  have hfac : ∀ w', tf hα hβ i N w η0 thr L K1 r a w' h =
      if η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w') h) then a else 1 := by
    intro w'
    have h1 : ¬ thr < lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w' + K1) h) := by
      rw [not_lt, Zb_eq_zpos]; exact hthr _ (hB _)
    have h2 : ‖Zb hα hβ i N w (r + K1 * w') h‖ ≤ L := by rw [Zb_eq_zpos]; exact hB _
    unfold tf
    rw [ite_eq_right h1]
    by_cases h3 : η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w') h)
    · rw [ite_eq_left ⟨h3, h2⟩, ite_eq_left h3]
    · rw [ite_eq_right (fun h => h3 h.1), ite_eq_right h3]
  have hfac1 : ∀ w', 1 ≤ tf hα hβ i N w η0 thr L K1 r a w' h := by
    intro w'; rw [hfac]; split_ifs
    · exact ha1
    · exact le_rfl
  have hmono : Monotone fun n => Y n h := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [Y, tY, Finset.prod_range_succ]
    exact le_mul_of_one_le_right zero_le (hfac1 n)
  have hgrow : ∀ m : ℕ, ∃ n, a ^ m ≤ Y n h := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp [Y, tY]⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨w', hw', hv⟩ := hvis n
      refine ⟨w' + 1, ?_⟩
      simp only [Y, tY, Finset.prod_range_succ]
      rw [hfac, ite_eq_left hv, pow_succ]
      exact mul_le_mul_left (hn.trans (hmono hw')) a
  -- conclude
  have hge : ∀ m : ℕ, a ^ m ≤ liminf (fun n => Y n h) atTop := by
    intro m
    obtain ⟨n, hn⟩ := hgrow m
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop n] with n' hn'
    exact hn.trans (hmono hn')
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro ε
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt ha').eventually_ge_atTop (ε : ℝ) |>.exists
  calc (ε : ℝ≥0∞) ≤ a ^ m := by
        simp only [a]
        rw [← ENNReal.ofReal_pow (by linarith)]
        exact (ENNReal.ofReal_le_ofReal hm) |> le_trans (by simp)
    _ ≤ liminf (fun n => Y n h) atTop := hge m

end TrialsNull

end P2T

section P2V

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
lemma pigeon {P : ℕ → Prop} {K1 : ℕ} (hK : 0 < K1) (hP : ∀ m0, ∃ m, m0 ≤ m ∧ P m) :
    ∃ r, r < K1 ∧ ∀ w0, ∃ w', w0 ≤ w' ∧ P (r + K1 * w') := by
  by_contra hcon
  push Not at hcon
  choose! W hW using hcon
  set W' := (Finset.range K1).sup W
  obtain ⟨m, hm, hPm⟩ := hP (K1 * W')
  have hr : m % K1 < K1 := Nat.mod_lt _ hK
  have hw : W (m % K1) ≤ m / K1 := by
    have h1 : W (m % K1) ≤ W' := Finset.le_sup (Finset.mem_range.2 hr)
    have h2 : W' ≤ m / K1 := (Nat.le_div_iff_mul_le hK).2 (by linarith [mul_comm K1 W'])
    exact h1.trans h2
  have := hW (m % K1) hr (m / K1) hw
  rw [Nat.mod_add_div] at this
  exact this hPm

lemma phi_le_of_abs (s : ℝ) : phi s ≤ Real.exp |s| + |s| := by
  unfold phi
  have h1 := Real.exp_le_exp.2 (le_abs_self s)
  have h2 := neg_abs_le s
  linarith

lemma lvG_le_thr {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℝ × ℝ} (hz : ‖z‖ ≤ L) :
    lvG a b z ≤ (a + b) * (Real.exp L + L) := by
  rw [norm_prod_eq] at hz
  have hu : |z.1| ≤ L := (le_max_left _ _).trans hz
  have hv : |z.2| ≤ L := (le_max_right _ _).trans hz
  have h1 : phi z.1 ≤ Real.exp L + L := (phi_le_of_abs _).trans (by linarith [Real.exp_le_exp.2 hu])
  have h2 : phi z.2 ≤ Real.exp L + L := (phi_le_of_abs _).trans (by linarith [Real.exp_le_exp.2 hv])
  unfold lvG
  nlinarith [phi_nonneg z.1, phi_nonneg z.2]

section Unbounded

variable {α β : Fin 2 → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {k : Fin 2 → ℝ}

/-- **Almost-sure unboundedness of the switched positions.** -/
theorem ref_unbounded (hk : ∀ j, 0 < k j) (i : Fin 2) (hs1 : sR α β i ≠ 1) {w : ℝ × ℝ} (hw : w ≠
    0) :
    ∀ᵐ h ∂refMeasure k i, ∀ L : ℝ, ∃ n, L < ‖zpos (nfl hα hβ) w i h n‖ := by
  obtain ⟨N, hN, c, η0, θ, K, hc, hη0, hθ, hK, hbound⟩ := part1_ref hα hβ hk i hs1
  have hfin : ∀ z : ℝ × ℝ, z ≠ 0 → ∫⁻ h, gbound hα hβ i N c η0 z h ∂refMeasure k i ≠ ⊤ :=
    fun z hz => ne_top_of_le_ne_top (by simp) (hbound z hz)
  have hvis := inf_visits hα hβ i N c η0 hk hfin hw
  have hc' : Continuous (lvG (α i) (β i)) := (goodField_lv (hα i) (hβ i)).hG.continuous
  -- for each integer bound the bounded event is null
  have hBL : ∀ L : ℕ, refMeasure k i {h | (∀ n, ‖zpos (nfl hα hβ) w i h n‖ ≤ L) ∧
      ∀ m0, ∃ m, m0 ≤ m ∧ η0 < lvG (α i) (β i) (Zb hα hβ i N w m h)} = 0 := by
    intro L
    set thr := (α i + β i) * (Real.exp L + L)
    have hthr : ∀ z : ℝ × ℝ, ‖z‖ ≤ L → lvG (α i) (β i) z ≤ thr := fun z hz => lvG_le_thr (hα i) (hβ
        i) hz
    set K' := {z : ℝ × ℝ | η0 ≤ lvG (α i) (β i) z ∧ ‖z‖ ≤ L}
    have hK'c : IsCompact K' := by
      refine (isCompact_closedBall (0 : ℝ × ℝ) L).of_isClosed_subset ?_ ?_
      · exact (isClosed_le continuous_const hc').inter (isClosed_le continuous_norm
          continuous_const)
      · intro z hz; rw [mem_closedBall, dist_zero_right]; exact hz.2
    have hK'0 : ∀ z ∈ K', z ≠ 0 := by
      intro z hz h0
      have h1 := hz.1; rw [h0] at h1
      have : lvG (α i) (β i) 0 = 0 := by simp [lvG, phi]
      linarith
    have hr1 := rplus_gt_one hα hβ i hs1
    obtain ⟨K0, hK0⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr1).eventually_gt_atTop (thr /
        η0)).exists
    set K1 := K0 + 1
    have hK1 : 0 < K1 := Nat.succ_pos _
    have hgrow : thr < rplus α β i ^ (N * K1) * η0 := by
      have h1 : rplus α β i ^ K0 ≤ rplus α β i ^ (N * K1) :=
        pow_le_pow_right₀ hr1.le (by simp only [K1]; nlinarith)
      have h2 := (div_lt_iff₀ hη0).1 hK0
      nlinarith
    obtain ⟨q, hq0, hq⟩ := uniform_success hα hβ i hk hK'c hK'0 (N * K1) thr (fun z hz => by
      have := pow_pos (lt_trans zero_lt_one hr1) (N * K1)
      calc thr < rplus α β i ^ (N * K1) * η0 := hgrow
        _ ≤ rplus α β i ^ (N * K1) * lvG (α i) (β i) z := by gcongr; exact hz.1)
    -- a real success probability
    set q2 : ℝ≥0∞ := min q (1 / 2)
    have hq2pos : 0 < q2 := lt_min hq0 (by norm_num)
    have hq2le : q2 ≤ 1 / 2 := min_le_right _ _
    have hq2top : q2 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq2le
    set q' := q2.toReal
    have hq'pos : 0 < q' := ENNReal.toReal_pos hq2pos.ne' hq2top
    have hq'le : q' ≤ 1 / 2 := by
      have := ENNReal.toReal_mono (by norm_num) hq2le
      simpa using this
    set a' := 1 / (1 - q')
    have ha' : 1 < a' := by
      simp only [a']; rw [lt_div_iff₀ (by linarith)]; linarith
    have haq : ENNReal.ofReal a' * (1 - q2) ≤ 1 := by
      rw [← ENNReal.ofReal_toReal hq2top, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq'pos.le,
        ← ENNReal.ofReal_mul (by simp only [a']; positivity)]
      apply ENNReal.ofReal_le_ofReal
      simp only [a']; rw [div_mul_cancel₀ _ (by linarith)]
    have hsucc : ∀ z : ℝ × ℝ, η0 ≤ lvG (α i) (β i) z → ‖z‖ ≤ L →
        q2 ≤ refMeasure k i {g | thr < lvG (α i) (β i) (Zb hα hβ i N z K1 g)} := by
      intro z h1 h2
      have := hq z ⟨h1, h2⟩
      have he : ∀ g, Zb hα hβ i N z K1 g = zpos (nfl hα hβ) z i g (2 * (N * K1)) := by
        intro g; rw [Zb_eq_zpos, mul_assoc]
      simp_rw [he]
      exact (min_le_left _ _).trans this
    have hnull : ∀ r < K1, refMeasure k i {h | (∀ n, ‖zpos (nfl hα hβ) w i h n‖ ≤ L) ∧
        ∀ w0, ∃ w', w0 ≤ w' ∧ η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w (r + K1 * w') h)} = 0 :=
      fun r _ => trials_null hα hβ k i N w η0 thr L K1 r hk ha' haq hsucc hthr
    refine measure_mono_null ?_ (measure_biUnion_null_iff (Set.finite_lt_nat K1).countable |>.2
        hnull)
    intro h ⟨hB, hv⟩
    obtain ⟨r, hr, hr'⟩ := pigeon hK1 (P := fun m => η0 ≤ lvG (α i) (β i) (Zb hα hβ i N w m h))
      (fun m0 => by obtain ⟨m, hm, hlt⟩ := hv m0; exact ⟨m, hm, hlt.le⟩)
    exact Set.mem_iUnion₂.2 ⟨r, hr, hB, hr'⟩
  have hall : ∀ᵐ h ∂refMeasure k i, ∀ L : ℕ, ¬ ((∀ n, ‖zpos (nfl hα hβ) w i h n‖ ≤ L) ∧
      ∀ m0, ∃ m, m0 ≤ m ∧ η0 < lvG (α i) (β i) (Zb hα hβ i N w m h)) := by
    rw [ae_all_iff]
    intro L
    rw [ae_iff]
    simp only [not_not]
    exact hBL L
  filter_upwards [hall, hvis] with h h1 h2 L
  by_contra hcon
  push Not at hcon
  apply h1 ⌈L⌉₊
  exact ⟨fun n => (hcon n).trans (Nat.le_ceil L), h2⟩

end Unbounded

end P2V

section P2F

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology
open WantedExt.Biology.SwitchingLotkaVolterraWanted
/-! # Part 2 for the given process -/

variable (p : Params)

lemma logc_expc (w : ℝ × ℝ) : logc p (expc p w) = w := by
  have hP := eP_pos p
  have hQ := eQ_pos p
  simp only [logc, expc]
  rw [mul_div_cancel_left₀ _ hP.ne', mul_div_cancel_left₀ _ hQ.ne', Real.log_exp, Real.log_exp]

lemma lvPath_of_process {X : ℝ → ℝ × ℝ} {I : ℝ → Fin 2}
    (hp : ∀ t, 0 ≤ t → 0 < (X t).1 ∧ 0 < (X t).2) (hc : ContinuousOn X (Ici 0))
    (hj : ∀ T : ℝ, 0 ≤ T → ∃ J : Finset ℝ, ∀ t ∈ Icc 0 T, t ∉ J → ContinuousAt I t)
    (hd : ∀ t, 0 ≤ t → ContinuousAt I t → HasDerivAt X (p.field (I t) (X t)) t) :
    LVPath (lα p) (lβ p) (fun t => logc p (X t)) 0 where
  cont := (continuousOn_logc p).comp hc (fun t ht => hp t ht)
  deriv T := by
    rcases le_total T 0 with hT | hT
    · exact ⟨∅, fun t ht htT _ => absurd (ht.trans htT) (not_lt.2 hT)⟩
    · obtain ⟨J, hJ⟩ := hj T hT
      refine ⟨J, fun t ht htT htJ => ⟨I t, ?_⟩⟩
      have hI := hJ t ⟨ht.le, htT.le⟩ htJ
      exact hasDerivAt_logc p (hd t ht.le hI) (hp t ht.le).1 (hp t ht.le).2

lemma ereal_eq_top_of_frequently {f : ℝ → ℝ} (h : ∀ M : ℝ, ∀ a : ℝ, ∃ t, a ≤ t ∧ M ≤ f t) :
    Filter.limsup (fun t => (f t : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have : ((y + 1 : ℝ) : EReal) ≤ Filter.limsup (fun t => (f t : EReal)) atTop := by
    apply le_limsup_of_frequently_le _ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨t, ht, hM⟩ := h (y + 1) a
    exact ⟨t, ht, EReal.coe_le_coe_iff.2 hM⟩
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) this

lemma ereal_liminf_eq_zero {f : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < f t)
    (h : ∀ ε : ℝ, 0 < ε → ∀ a : ℝ, ∃ t, a ≤ t ∧ f t ≤ ε) :
    Filter.liminf (fun t => (f t : EReal)) atTop = 0 := by
  apply le_antisymm
  · have hle : ∀ ε : ℝ, 0 < ε → Filter.liminf (fun t => (f t : EReal)) atTop ≤ (ε : EReal) := by
      intro ε hε
      apply liminf_le_of_frequently_le _ (by isBoundedDefault)
      rw [Filter.frequently_atTop]
      intro a
      obtain ⟨t, ht, hf⟩ := h ε hε a
      exact ⟨t, ht, EReal.coe_le_coe_iff.2 hf⟩
    induction h' : Filter.liminf (fun t => (f t : EReal)) atTop using EReal.rec with
    | bot => exact bot_le
    | top => have := hle 1 one_pos; rw [h'] at this; exact absurd this (not_le.2 (EReal.coe_lt_top
        1))
    | coe r =>
      rw [h'] at hle
      apply EReal.coe_le_coe_iff.2
      by_contra hcon
      push Not at hcon
      have := EReal.coe_le_coe_iff.1 (hle (r / 2) (by linarith))
      linarith
  · apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    exact EReal.coe_nonneg.2 (hpos t ht).le

/-- **Part 2** (almost-sure oscillation). -/
theorem part2_main
    (hnoncoll : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
      (p.field 0 z).1 * (p.field 1 z).2 - (p.field 0 z).2 * (p.field 1 z).1 ≠ 0)
    {Ω : Type} [MeasurableSpace Ω]
    (X : Ω → ℝ → ℝ × ℝ) (I : Ω → ℝ → Fin 2)
    (law : (ℝ × ℝ) → Fin 2 → Measure Ω)
    (hprob : ∀ x i, IsProbabilityMeasure (law x i))
    (hImeas : Measurable (Function.uncurry I))
    (hinit : ∀ x i, ∀ᵐ ω ∂(law x i), X ω 0 = x ∧ I ω 0 = i)
    (hpos : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → 0 < (X ω t).1 ∧ 0 < (X ω t).2)
    (hcont : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ContinuousOn (X ω) (Set.Ici 0))
    (hjumps : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ T : ℝ, 0 ≤ T →
        ∃ J : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ J → ContinuousAt (I ω) t)
    (hode : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → ContinuousAt (I ω) t →
        HasDerivAt (X ω) (p.field (I ω t) (X ω t)) t)
    (hswitch : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ (t : ℕ → ℝ), StrictMono t → 0 ≤ t 0 →
      ∀ (s : ℕ → Fin 2), ∀ n : ℕ,
        (law x i).real {ω | ∀ j ≤ n, I ω (t j) = s j} =
          p.transProb i (s 0) (t 0) *
            ∏ j ∈ Finset.range n, p.transProb (s j) (s (j + 1)) (t (j + 1) - t j)) :
    ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → x₀ ≠ p.equilibrium → ∀ i : Fin 2,
      ∀ᵐ ω ∂(law x₀ i),
        Filter.limsup (fun t : ℝ => ((X ω t).1 : EReal)) Filter.atTop = ⊤ ∧
        Filter.limsup (fun t : ℝ => ((X ω t).2 : EReal)) Filter.atTop = ⊤ ∧
        Filter.liminf (fun t : ℝ => ((X ω t).1 : EReal)) Filter.atTop = 0 ∧
        Filter.liminf (fun t : ℝ => ((X ω t).2 : EReal)) Filter.atTop = 0 := by
  intro x₀ hx1 hx2 hxe i
  have hα := lα_pos p
  have hβ := lβ_pos p
  have := hprob x₀ i
  obtain ⟨Hh, hHm, hHlaw, hHae⟩ := process_repr p (law x₀ i) X I hImeas x₀ i (hinit x₀ i)
    (hpos x₀ i hx1 hx2) (hcont x₀ i hx1 hx2) (hjumps x₀ i hx1 hx2) (hode x₀ i hx1 hx2)
    (hswitch x₀ i hx1 hx2)
  have hfl : flL p = nfl hα hβ := rfl
  rw [hfl] at hHae
  have hw := logc_ne_zero p hx1 hx2 hxe
  have hunb := ref_unbounded hα hβ p.k_pos i (sR_ne_one_of_noncoll p hnoncoll i) hw
  rw [← hHlaw] at hunb
  have hunb' := ae_of_ae_map hHm.aemeasurable hunb
  have hP := eP_pos p
  have hQ := eQ_pos p
  filter_upwards [hHae, hunb', hpos x₀ i hx1 hx2, hcont x₀ i hx1 hx2, hjumps x₀ i hx1 hx2,
    hode x₀ i hx1 hx2] with ω hrep hub hp hc hj hd
  set W : ℝ → ℝ × ℝ := fun t => logc p (X ω t)
  have hW : LVPath (lα p) (lβ p) W 0 := lvPath_of_process p hp hc hj hd
  have hXW : ∀ t, 0 ≤ t → X ω t = expc p (W t) := fun t ht => (expc_logc p (hp t ht).1 (hp t
      ht).2).symm
  -- far points after any time
  have hfar : ∀ L T : ℝ, 0 ≤ T → ∃ t, T ≤ t ∧ L ≤ ‖W t‖ := by
    intro L T hT
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (hW.cont.mono Icc_subset_Ici_self)
    obtain ⟨n, hn⟩ := hub (max L (B + 1))
    have hjt0 := jt_nonneg hrep.1 n
    have hWn : W (jt (Hh ω) n) = zpos (nfl hα hβ) (logc p x₀) i (Hh ω) n := by
      simp only [W]
      rw [hrep.2 _ hjt0, logc_expc, swPath_jt (fl := nfl hα hβ) (fun j z => gflow_zero _ z) hrep.1]
    refine ⟨jt (Hh ω) n, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have := hB _ ⟨hjt0, hcon.le⟩
      rw [hWn] at this
      linarith [le_max_right L (B + 1)]
    · rw [hWn]; exact (le_max_left _ _).trans hn.le
  have haxes : ∀ M T : ℝ, 0 ≤ T → Ax1 W T M ∧ Ax2 W T M ∧ Ax3 W T M ∧ Ax4 W T M := by
    intro M T hT
    obtain ⟨L, -, hL⟩ := all_axes hα hβ M
    exact hL hW hT (hfar L T hT)
  refine ⟨ereal_eq_top_of_frequently (fun M a => ?_), ereal_eq_top_of_frequently (fun M a => ?_),
    ereal_liminf_eq_zero (fun t ht => (hp t ht).1) (fun ε hε a => ?_),
    ereal_liminf_eq_zero (fun t ht => (hp t ht).2) (fun ε hε a => ?_)⟩
  · obtain ⟨t, ht, -, hu⟩ := (haxes (Real.log (max M 1 / eP p)) (max a 0) (le_max_right _ _)).1
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    rw [hXW t ht0]
    simp only [expc]
    calc M ≤ max M 1 := le_max_left _ _
      _ = eP p * Real.exp (Real.log (max M 1 / eP p)) := by
          rw [Real.exp_log (div_pos (lt_max_of_lt_right one_pos) hP)]; field_simp
      _ ≤ eP p * Real.exp (W t).1 := by gcongr
  · obtain ⟨t, ht, -, hv⟩ := (haxes (Real.log (max M 1 / eQ p)) (max a 0) (le_max_right _ _)).2.1
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    rw [hXW t ht0]
    simp only [expc]
    calc M ≤ max M 1 := le_max_left _ _
      _ = eQ p * Real.exp (Real.log (max M 1 / eQ p)) := by
          rw [Real.exp_log (div_pos (lt_max_of_lt_right one_pos) hQ)]; field_simp
      _ ≤ eQ p * Real.exp (W t).2 := by gcongr
  · obtain ⟨t, ht, -, hu⟩ := (haxes (-Real.log (ε / eP p)) (max a 0) (le_max_right _ _)).2.2.1
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    rw [hXW t ht0]
    simp only [expc]
    rw [neg_neg] at hu
    calc eP p * Real.exp (W t).1 ≤ eP p * Real.exp (Real.log (ε / eP p)) := by gcongr
      _ = ε := by rw [Real.exp_log (div_pos hε hP)]; field_simp
  · obtain ⟨t, ht, -, hv⟩ := (haxes (-Real.log (ε / eQ p)) (max a 0) (le_max_right _ _)).2.2.2
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    rw [hXW t ht0]
    simp only [expc]
    rw [neg_neg] at hv
    calc eQ p * Real.exp (W t).2 ≤ eQ p * Real.exp (Real.log (ε / eQ p)) := by gcongr
      _ = ε := by rw [Real.exp_log (div_pos hε hQ)]; field_simp

end P2F

end WantedExt.Biology.SwitchingLotkaVolterraWanted

public section

namespace WantedExt.Biology.SwitchingLotkaVolterraWanted

open MeasureTheory Filter
open scoped BigOperators

-- The joint measurability `hXmeas` of the population process is part of the model's standard
-- regularity and is not used by the proof.
set_option linter.unusedVariables false in
/-- **Random switching prevents convergence to the common equilibrium.** Let the
Lotka–Volterra coefficients and jump rates be positive (`Params`), let the two
systems share the common equilibrium `(p, q) = (c₀ / d₀, a₀ / b₀)` (`common`),
and suppose `F⁰, F¹` are not collinear (`hnoncoll`). Let `(X, I)` be the piecewise
deterministic Markov process with laws `law x i` indexed by the initial
condition: each law is a probability measure (`hprob`), the processes are jointly
measurable (`hXmeas`, `hImeas`), start from `(x, i)` (`hinit`), stay in the open
positive quadrant (`hpos`), have continuous population paths (`hcont`), finitely
many switches on each compact time interval (`hjumps`), solve `Ẋ = Fᴵ(X)` wherever
the discrete component does not jump (`hode`), and switch as the two-state
continuous-time Markov chain with jump rates `k₀, k₁` (`hswitch`, via its
finite-dimensional distributions). Then there exist `ε > 0`, `η > 1`, `θ > 0`
and `C > 0` such that for every `x` in the open positive quadrant minus `(p, q)`
and every `i`, `E_{x,i}[η ^ τ^ε] ≤ C (1 + d(x, (p, q)) ^ (-θ))` with `d` the
Euclidean distance, and from every such initial condition, almost surely
`limsup xₜ = limsup yₜ = +∞` and `liminf xₜ = liminf yₜ = 0`.

The non-collinearity hypothesis is read existentially (the fields are independent
at some point of the open positive quadrant), since both fields vanish at the
common equilibrium. Joint measurability is the standard regularity condition
making the exit time and the expectations well defined.

Sources: A. Hening and E. Strickler, "On a Predator-Prey System with Random
Switching that Never Converges to its Equilibrium", SIAM J. Math. Anal. 51
(2019), 3625–3640, doi:10.1137/18m1196042, Section 1 (model, dichotomy, main
theorem); arXiv:1710.01220, doi:10.48550/arXiv.1710.01220, Sections 1–3. -/
theorem switching_prevents_convergence (p : Params)
    (hnoncoll : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
      (p.field 0 z).1 * (p.field 1 z).2 - (p.field 0 z).2 * (p.field 1 z).1 ≠ 0)
    {Ω : Type} [MeasurableSpace Ω]
    (X : Ω → ℝ → ℝ × ℝ) (I : Ω → ℝ → Fin 2)
    (law : (ℝ × ℝ) → Fin 2 → Measure Ω)
    (hprob : ∀ x i, IsProbabilityMeasure (law x i))
    (hXmeas : Measurable (Function.uncurry X))
    (hImeas : Measurable (Function.uncurry I))
    (hinit : ∀ x i, ∀ᵐ ω ∂(law x i), X ω 0 = x ∧ I ω 0 = i)
    (hpos : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → 0 < (X ω t).1 ∧ 0 < (X ω t).2)
    (hcont : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ContinuousOn (X ω) (Set.Ici 0))
    (hjumps : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ T : ℝ, 0 ≤ T →
        ∃ J : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ J → ContinuousAt (I ω) t)
    (hode : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → ContinuousAt (I ω) t →
        HasDerivAt (X ω) (p.field (I ω t) (X ω t)) t)
    (hswitch : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ (t : ℕ → ℝ), StrictMono t → 0 ≤ t 0 →
      ∀ (s : ℕ → Fin 2), ∀ n : ℕ,
        (law x i).real {ω | ∀ j ≤ n, I ω (t j) = s j} =
          p.transProb i (s 0) (t 0) *
            ∏ j ∈ Finset.range n, p.transProb (s j) (s (j + 1)) (t (j + 1) - t j)) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 1 < η ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → x ≠ p.equilibrium → ∀ i : Fin 2,
        ∫⁻ ω, (if p.exitTime X ε ω = ⊤ then ⊤
            else ENNReal.ofReal (Real.rpow η (p.exitTime X ε ω).toReal)) ∂(law x i) ≤
          ENNReal.ofReal (C * (1 + Real.rpow (Params.euclidDist x p.equilibrium) (-θ)))) ∧
    ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → x₀ ≠ p.equilibrium → ∀ i : Fin 2,
      ∀ᵐ ω ∂(law x₀ i),
        Filter.limsup (fun t : ℝ => ((X ω t).1 : EReal)) Filter.atTop = ⊤ ∧
        Filter.limsup (fun t : ℝ => ((X ω t).2 : EReal)) Filter.atTop = ⊤ ∧
        Filter.liminf (fun t : ℝ => ((X ω t).1 : EReal)) Filter.atTop = 0 ∧
        Filter.liminf (fun t : ℝ => ((X ω t).2 : EReal)) Filter.atTop = 0 :=
  ⟨part1_main p hnoncoll X I law hprob hImeas hinit hpos hcont hjumps hode hswitch,
    part2_main p hnoncoll X I law hprob hImeas hinit hpos hcont hjumps hode hswitch⟩

end WantedExt.Biology.SwitchingLotkaVolterraWanted

end

