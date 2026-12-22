/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ImmigrationDeath
public import MathlibExt.Probability.Distributions.PoissonMixture
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Noise in a gene driven by its ancestors

Wang and He, §5.2, condition on the current upstream state `Y = i` and use stationary moment
balance. Here we instead derive a pathwise result for a reduced model: condition on the whole
upstream trajectory. Between its jumps the only count transitions are `n → n + 1` at the
upstream synthesis rate and `n → n - 1` at rate `G n`. We propagate the forward equations on
each holding interval and pass to the infinite past. Time zero is the observation time.

The graph lemma identifies which rates depend only on the ancestors. It does not construct
conditional count trajectories from a stationary joint network law. The cohort and limit
theorems state their dynamical hypotheses explicitly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology Nat NNReal

namespace Biology.GeneExpression

/-- Let an edge point from a regulator to its target. Suppose each gene's pair of synthesis
and per-molecule death rates only depends on itself and its direct regulators. If `k` is on
no directed cycle and changing only `k` cannot change its synthesis rate, then agreement on
the strict ancestors other than `k` suffices for agreement of its synthesis rate and of both
rates at every ancestor. Interior states can be included among the vertices.

Sources: Wang and He (2023), §5.1, Eq. (3), and §5.2, first paragraph of the proof of
Proposition 2 (https://doi.org/10.1007/s00285-023-01924-6). -/
theorem ancestralRates_autonomous {ι : Type*} (R : ι → ι → Prop) (k : ι)
    (rate : ι → (ι → ℕ) → ℝ≥0 × ℝ≥0)
    (hloc : ∀ j x y, (∀ i, i = j ∨ R i j → x i = y i) → rate j x = rate j y)
    (hcycle : ¬ Relation.TransGen R k k)
    (hnoself : ∀ x y, (∀ i, i ≠ k → x i = y i) → (rate k x).1 = (rate k y).1)
    {x y : ι → ℕ} (hxy : ∀ i, i ≠ k → Relation.TransGen R i k → x i = y i) :
    (rate k x).1 = (rate k y).1 ∧
      ∀ j, Relation.TransGen R j k → rate j x = rate j y := by
  classical
  have agree {i} (hp : Relation.TransGen R i k) : x i = y i := by
    exact hxy i (fun h => hcycle (h ▸ hp)) hp
  let z := Function.update x k (y k)
  constructor
  · refine (hnoself x z (fun i hi => (Function.update_of_ne hi _ _).symm)).trans ?_
    apply congrArg Prod.fst (hloc k z y ?_)
    rintro i (rfl | he)
    · simp [z]
    · by_cases hik : i = k
      · subst i
        simp [z]
      · simpa [z, Function.update_of_ne hik] using agree (.single he)
  · intro j hj
    apply hloc
    rintro i (rfl | he)
    · exact agree hj
    · exact agree (Relation.TransGen.head he hj)

/-- Evolution from an empty count at time `a`, conditional on a locally finite sequence of
upstream jumps. On each holding interval the input `F` is constant in its interior. The
count law at the right endpoint is obtained by evolving the incoming law for the length of
that interval with the frozen-rate one-step forward equations. The auxiliary trajectory is
the frozen evolution, so its values after the next upstream jump are not used as observations.

Sources: Wang and He (2023), §5.1, Eq. (3), and §5.2, proof of Proposition 2
(https://doi.org/10.1007/s00285-023-01924-6); the holding-interval formulation is derived here. -/
inductive UpstreamEvolution (F : ℝ → ℝ≥0) (G a : ℝ) : ℝ → (ℕ → ℝ) → Prop where
  /-- At time `a` the count has point mass at zero.

Sources: empty initial condition chosen here for the model in Wang and He (2023), §5.2. -/
  | empty : UpstreamEvolution F G a a (fun n => if n = 0 then 1 else 0)
  /-- Advance from `b` to `c` using the bounded forward evolution with frozen synthesis rate `r`.

Sources: Wang and He (2023), §5.2, proof of Proposition 2, one-step transition rates. -/
  | hold {b c : ℝ} {p : ℕ → ℝ} {r : ℝ≥0} (prev : UpstreamEvolution F G a b p)
      (hbc : b ≤ c) (rate : ∀ s ∈ Ioo b c, F s = r) (q : ℝ → ℕ → ℝ)
      (initial : q 0 = p) (bound : ∀ t n, 0 ≤ t → |q t n| ≤ 1)
      (forward : ∀ n t, 0 ≤ t → HasDerivWithinAt (fun u => q u n)
        (immigrationDeathFlow r G (q t) n) (Ici 0) t) :
      UpstreamEvolution F G a c (q (c - b))

/-- `exp(-r) rⁿ/n!`, used also at real arguments when differentiating the mass.

Sources: Wang and He (2023), §2, stationary Poisson mass function. -/
private noncomputable abbrev mass (r : ℝ) (n : ℕ) := exp (-r) * r ^ n / n !

private lemma mass_bound {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : |mass r n| ≤ 1 := by
  rw [abs_of_nonneg (by positivity : 0 ≤ mass r n)]
  apply le_hasSum (hasSum_one_poissonMeasure ⟨r, hr⟩) n
  intro k _
  exact div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hr k)) (Nat.cast_nonneg _)

private lemma mass_succ (r : ℝ) (n : ℕ) : (n + 1 : ℝ) * mass r (n + 1) = r * mass r n := by
  simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma flow_mass (r f G : ℝ) (n : ℕ) : immigrationDeathFlow f G (mass r) n =
    (f - G * r) * ((match n with | 0 => 0 | k + 1 => mass r k) - mass r n) := by
  cases n with
  | zero =>
    simp only [immigrationDeathFlow]
    linear_combination G * mass_succ r 0
  | succ k =>
    simp only [immigrationDeathFlow]
    have h := mass_succ r (k + 1)
    push_cast at h
    linear_combination G * h - G * mass_succ r k

private lemma deriv_mass (r : ℝ) (n : ℕ) : HasDerivAt (fun x => mass x n)
    ((match n with | 0 => 0 | k + 1 => mass r k) - mass r n) r := by
  cases n with
  | zero => simpa [mass] using (hasDerivAt_id r).neg.exp
  | succ k =>
    have h := (((hasDerivAt_id r).neg.exp).mul ((hasDerivAt_id r).pow (k + 1))).div_const
      ((k + 1).factorial : ℝ)
    apply h.congr_deriv
    change _ = mass r k - mass r (k + 1)
    simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, id_eq,
      Pi.neg_apply, Pi.pow_apply, Nat.add_sub_cancel, mul_one]
    field_simp
    ring

/-- The mean after holding an immigration rate `f` for time `t`, starting with mean `l`.

Sources: derived here from Wang and He (2023), §5.2, proof of Proposition 2. -/
private noncomputable def evolvedMean (l f G t : ℝ) :=
  l * exp (-(G * t)) + f / G * (1 - exp (-(G * t)))

private lemma evolvedMean_nonneg {l f G t : ℝ} (hl : 0 ≤ l) (hf : 0 ≤ f) (hG : 0 < G)
    (ht : 0 ≤ t) : 0 ≤ evolvedMean l f G t := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hG.le ht))
  exact add_nonneg (mul_nonneg hl (exp_pos _).le)
    (mul_nonneg (div_nonneg hf hG.le) (sub_nonneg.2 he))

private lemma deriv_mean (l f : ℝ) {G : ℝ} (hG : 0 < G) (t : ℝ) :
    HasDerivAt (evolvedMean l f G) (f - G * evolvedMean l f G t) t := by
  have h := (((hasDerivAt_id t).const_mul G).neg.exp)
  apply ((h.const_mul l).add ((h.const_sub 1).const_mul (f / G))).congr_deriv
  change l * (exp (-(G * t)) * -(G * 1)) + f / G * -(exp (-(G * t)) * -(G * 1)) = _
  unfold evolvedMean
  field_simp
  ring

private lemma frozen_poisson {l f G : ℝ} (hl : 0 ≤ l) (hf : 0 ≤ f) (hG : 0 < G)
    (q : ℝ → ℕ → ℝ) (hinit : q 0 = mass l) (hb : ∀ t n, 0 ≤ t → |q t n| ≤ 1)
    (hd : ∀ n t, 0 ≤ t → HasDerivWithinAt (fun u => q u n)
      (immigrationDeathFlow f G (q t) n) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    q t = mass (evolvedMean l f G t) := by
  let v := fun s n => mass (evolvedMean l f G s) n
  have hv n s : HasDerivAt (fun u => v u n) (immigrationDeathFlow f G (v s) n) s := by
    rw [flow_mass, mul_comm]
    exact (deriv_mass _ _).comp s (deriv_mean l f hG s)
  let k := immigrationDeathLaw f G 0
  let w := fun s n => q s n - v s n + k s n
  have hw : IsImmigrationDeathForward f G 0 w := by
    constructor
    · intro n
      simp [w, v, k, hinit, evolvedMean, immigrationDeathLaw_time_zero]
    · intro n s hs
      have D := ((hd n s hs).sub (hv n s).hasDerivWithinAt).add
        (hasDerivAt_immigrationDeathLaw hG.ne' f 0 s n).hasDerivWithinAt
      apply D.congr_deriv
      cases n <;> simp only [immigrationDeathFlow, w, k] <;> ring
  have hwb s n (hs : 0 ≤ s) : |w s n| ≤ 3 := by
    have hkn := immigrationDeathLaw_nonneg hf hG hs 0
    have hk : k s n ≤ 1 := le_hasSum (hasSum_immigrationDeathLaw f G 0 s) n (fun i _ => hkn i)
    have hx := abs_le.mp (hb s n hs)
    have hy := abs_le.mp (mass_bound (evolvedMean_nonneg hl hf hG hs) n)
    change |q s n - mass (evolvedMean l f G s) n + k s n| ≤ 3
    have hk0 : 0 ≤ k s n := hkn n
    rw [abs_le]
    constructor <;> linarith
  funext n
  have he := congrFun (hw.eq_immigrationDeathLaw hG hwb ht) n
  change q t n - mass (evolvedMean l f G t) n + k t n = k t n at he
  linarith

private lemma weighted_const {F : ℝ → ℝ≥0} {b c G : ℝ} {r : ℝ≥0} (hG : 0 < G)
    (hbc : b ≤ c) (hr : ∀ s ∈ Ioo b c, F s = r) :
    (∫ s in b..c, F s * exp (G * s)) = r / G * (exp (G * c) - exp (G * b)) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hbc (g := fun s => (r : ℝ) * exp (G * s))
    (fun s hs => by rw [hr s hs])]
  have h (s : ℝ) : HasDerivAt (fun x => (r : ℝ) / G * exp (G * x)) (r * exp (G * s)) s := by
    apply (((((hasDerivAt_id s).const_mul G).exp).const_mul ((r : ℝ) / G))).congr_deriv
    change (r : ℝ) / G * (exp (G * s) * (G * 1)) = r * exp (G * s)
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Starting empty, with constant per-molecule degradation `G > 0`, the conditional count
on any finite upstream history is Poisson with mean `exp(-G b) ∫ₐᵇ F(s) exp(G s) ds`.
No Poisson assumption on the count law is needed.

Sources: derived here for the ancestral immigration–death model of Wang and He (2023), §5.2,
proof of Proposition 2 (https://doi.org/10.1007/s00285-023-01924-6). -/
theorem UpstreamEvolution.poisson {F : ℝ → ℝ≥0} {G a b : ℝ} {p : ℕ → ℝ}
    (h : UpstreamEvolution F G a b p) (hG : 0 < G) :
    let l := exp (-(G * b)) * ∫ s in a..b, F s * exp (G * s)
    ∀ n, p n = exp (-l) * l ^ n / n ! := by
  suffices H : a ≤ b ∧ IntervalIntegrable (fun s => F s * exp (G * s)) volume a b ∧
      p = mass (exp (-(G * b)) * ∫ s in a..b, F s * exp (G * s)) by
    exact congrFun H.2.2
  induction h with
  | empty =>
    refine ⟨le_rfl, by simp, ?_⟩
    funext n
    cases n <;> simp [mass]
  | @hold b c p r _ hbc hr q hinit hb hd ih =>
    obtain ⟨hab, hi, hp⟩ := ih
    have hi' : IntervalIntegrable (fun s => F s * exp (G * s)) volume b c := by
      apply (intervalIntegrable_congr_uIoo (g := fun s => (r : ℝ) * exp (G * s)) ?_).2
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [uIoo_of_le hbc]
      exact fun s hs => congrArg (fun z : ℝ≥0 => (z : ℝ) * exp (G * s)) (hr s hs)
    refine ⟨hab.trans hbc, hi.trans hi', ?_⟩
    have hl := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
      (fun s => mul_nonneg (F s).coe_nonneg (exp_pos (G * s)).le)
    rw [frozen_poisson (mul_nonneg (exp_pos _).le hl) r.coe_nonneg hG q (hinit.trans hp) hb hd
      (sub_nonneg.2 hbc), ← intervalIntegral.integral_add_adjacent_intervals hi hi',
      weighted_const hG hbc hr]
    congr 1
    have hx : exp (-(G * (c - b))) = exp (-(G * c)) * exp (G * b) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [evolvedMean, hx, exp_neg]
    field_simp

/-- The mean number of surviving immigrants at time zero given the whole upstream history:
`Λ = ∫_{-∞}⁰ F(s) exp(G s) ds`. As with any real Bochner integral this is zero if not integrable.

Sources: derived here for the constant-degradation model of Wang and He (2023), §5.2,
Proposition 2 (https://doi.org/10.1007/s00285-023-01924-6). -/
noncomputable def pastIntensity (F : ℝ → ℝ≥0) (G : ℝ) : ℝ :=
  ∫ s in Iic 0, F s * exp (G * s)

/-- Along a fixed upstream path, the count masses at zero when started empty at `-N` converge
to the Poisson masses of mean `Λ`, provided the discounted input is integrable and `G > 0`.

Sources: derived here from the model in Wang and He (2023), §5.2, proof of Proposition 2
(https://doi.org/10.1007/s00285-023-01924-6); their proof instead uses moment equations. -/
theorem tendsto_poisson_of_upstreamEvolution {F : ℝ → ℝ≥0} {G : ℝ} {p : ℕ → ℕ → ℝ}
    (hG : 0 < G) (hp : ∀ N : ℕ, UpstreamEvolution F G (-N) 0 (p N))
    (hint : IntegrableOn (fun s => F s * exp (G * s)) (Iic 0)) (n : ℕ) :
    Tendsto (fun N => p N n) atTop
      (𝓝 (exp (-pastIntensity F G) * pastIntensity F G ^ n / n !)) := by
  have hc : Continuous (fun r : ℝ => mass r n) := by unfold mass; fun_prop
  have h := intervalIntegral_tendsto_integral_Iic 0 hint
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply ((hc.tendsto (pastIntensity F G)).comp h).congr
  intro N
  simpa [mass, Function.comp_def] using ((hp N).poisson hG n).symm

/-- `ρ` is the limiting count law under an upstream path law `P` if `ρ` is a probability
measure and there are measurable conditional count masses from the empty state at `-N` satisfying
the one-step forward equations along almost every upstream path. Their averages must converge
to `ρ{n}` for every `n`.
The path indexes the external input, including any interior factors. Stationarity of the
path law is not required by this definition.

Sources: Wang and He (2023), §5.2, proof of Proposition 2, limiting stationary probabilities
preceding Eq. (4) (https://doi.org/10.1007/s00285-023-01924-6). The pullback formulation is
used here to allow arbitrary stationary upstream histories. -/
def IsUpstreamCountLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Ω → ℝ → ℝ≥0) (G : ℝ) (ρ : Measure ℕ) : Prop :=
  IsProbabilityMeasure ρ ∧ ∃ p : ℕ → Ω → ℕ → ℝ,
    (∀ N n, AEStronglyMeasurable (fun ω => p N ω n) P) ∧
    (∀ᵐ ω ∂P, ∀ N : ℕ, UpstreamEvolution (F ω) G (-N) 0 (p N ω)) ∧
    ∀ n, Tendsto (fun N => ∫ ω, p N ω n ∂P) atTop (𝓝 (ρ.real {n}))

private lemma cohort_error (M : Measure (ℕ × ℕ)) [IsProbabilityMeasure M] (n : ℕ) :
    |M.real {z | z.2 = n} - M.real {z | z.1 + z.2 = n}| ≤ 1 - M.real {z | z.1 = 0} := by
  let A : Set (ℕ × ℕ) := {z | z.2 = n}
  let B : Set (ℕ × ℕ) := {z | z.1 + z.2 = n}
  let D : Set (ℕ × ℕ) := {z | z.1 = 0}
  have h₁ : A ⊆ B ∪ Dᶜ := by
    intro z hz
    by_cases h : z.1 = 0
    · exact Or.inl (by simpa [A, B, h] using hz)
    · exact Or.inr h
  have h₂ : B ⊆ A ∪ Dᶜ := by
    intro z hz
    by_cases h : z.1 = 0
    · exact Or.inl (by simpa [A, B, h] using hz)
    · exact Or.inr h
  have hA := (measureReal_mono (μ := M) h₁).trans (measureReal_union_le B Dᶜ)
  have hB := (measureReal_mono (μ := M) h₂).trans (measureReal_union_le A Dᶜ)
  have hc : M.real Dᶜ = 1 - M.real D := by
    simp [measureReal_compl (Set.to_countable D).measurableSet]
  change |M.real A - M.real B| ≤ 1 - M.real D
  rw [abs_le]
  constructor <;> linarith

/-- A stationary count need not be empty at the beginning of an observation window. Split its
count at zero into those already present at `-N` that survive and those born since `-N` that
survive. Assume the total has the same law `ρ` at each horizon, the new cohort has the averaged
one-step evolution from zero, and the old cohort started with law `ρ` and dies at rate `G` per
molecule without recruitment. For the old cohort only its zero-count probability is needed.
If `G > 0`, this implies the empty-start limit; no convergence or independence of the two
cohorts is a hypothesis.

Sources: derived here for the ancestral one-step model of Wang and He (2023), §5.2, Proposition 2
(https://doi.org/10.1007/s00285-023-01924-6). -/
theorem isUpstreamCountLimit_of_stationaryCohorts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : Ω → ℝ → ℝ≥0} {G : ℝ} {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hG : 0 < G) (p : ℕ → Ω → ℕ → ℝ) (hm : ∀ N n, AEStronglyMeasurable (fun ω => p N ω n) P)
    (hp : ∀ᵐ ω ∂P, ∀ N : ℕ, UpstreamEvolution (F ω) G (-N) 0 (p N ω))
    (M : ℕ → Measure (ℕ × ℕ)) [∀ N, IsProbabilityMeasure (M N)]
    (htotal : ∀ N n, (M N).real {z | z.1 + z.2 = n} = ρ.real {n})
    (hnew : ∀ N n, (M N).real {z | z.2 = n} = ∫ ω, p N ω n ∂P)
    (hold : ∀ N : ℕ, (M N).real {z | z.1 = 0} = ∫ m, immigrationDeathLaw 0 G m N 0 ∂ρ) :
    IsUpstreamCountLimit P F G ρ := by
  have hext : Tendsto (fun N : ℕ => (M N).real {z | z.1 = 0}) atTop (𝓝 1) := by
    simp_rw [hold]
    have H : Tendsto (fun N : ℕ => ∫ m, immigrationDeathLaw 0 G m N 0 ∂ρ) atTop
        (𝓝 (∫ _ : ℕ, (1 : ℝ) ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun _ => .of_discrete)
        (integrable_const _) (fun N => ae_of_all _ (fun m => ?_)) (ae_of_all _ (fun m => ?_))
      · have h₀ := immigrationDeathLaw_nonneg (le_refl 0) hG (Nat.cast_nonneg N) m
        rw [Real.norm_eq_abs, abs_of_nonneg (h₀ 0)]
        exact le_hasSum (hasSum_immigrationDeathLaw 0 G m N) 0 (fun i _ => h₀ i)
      · simpa [Function.comp_def] using (tendsto_immigrationDeathLaw hG 0 m 0).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using H
  refine ⟨inferInstance, p, hm, hp, fun n => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N => 1 - (M N).real {z | z.1 = 0})
    (fun _ => norm_nonneg _) (fun N => ?_) ?_
  · rw [Real.norm_eq_abs, ← htotal N n, ← hnew N n]
    exact cohort_error (M N) n
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hext

/-- The limiting count masses are obtained by mixing Poisson laws over the discounted input
on the whole past, assuming positive degradation, pathwise integrability almost surely, and
measurability of the mixing rate. This identifies the law, not just its first two moments.

Sources: derived here for the model of Wang and He (2023), §5.2, Proposition 2
(https://doi.org/10.1007/s00285-023-01924-6). -/
theorem IsUpstreamCountLimit.mixedPoisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ → ℝ≥0} {G : ℝ} {ρ : Measure ℕ}
    (h : IsUpstreamCountLimit P F G ρ) (hG : 0 < G)
    (hi : ∀ᵐ ω ∂P, IntegrableOn (fun s => F ω s * exp (G * s)) (Iic 0))
    (hm : AEMeasurable (fun ω => pastIntensity (F ω) G) P) (n : ℕ) :
    ρ {n} = ENNReal.ofReal (poissonMixtureReal (P.map (fun ω => pastIntensity (F ω) G)) n) := by
  obtain ⟨hρ, p, hmeas, hp, hlim⟩ := h
  rw [← ofReal_measureReal (measure_ne_top ρ {n})]
  apply congrArg ENNReal.ofReal
  rw [poissonMixtureReal, integral_map hm (by fun_prop)]
  apply tendsto_nhds_unique (hlim n)
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => hmeas N n)
    (integrable_const _) (fun N => ?_) ?_
  · filter_upwards [hp] with ω hω
    rw [(hω N).poisson hG n, Real.norm_eq_abs]
    apply mass_bound
    exact mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg_of_forall
      (by exact neg_nonpos.mpr (Nat.cast_nonneg N)) (fun s => by positivity))
  · filter_upwards [hp, hi] with ω hω hI
    exact tendsto_poisson_of_upstreamEvolution hG hω hI n

/-- For a positive-mean limiting count of an unregulated gene driven only by its ancestors,
positive constant per-molecule degradation, almost surely integrable discounted synthesis on
the past, and a square-integrable resulting intensity `Λ` give
`E W = E Λ`, `Var W = E W + Var Λ` and `Var W / E W ≥ 1`. The ratio is one exactly when
`Λ` is almost surely constant. The count law is the limit of the one-step equations, not an
assumed Poisson mixture. Contrapositively, a sub-Poissonian count rules out this no-feedback
model under the stated turnover and moment assumptions.

Sources: Wang and He (2023), §5.2, Proposition 2, Eqs. (4)–(12)
(https://doi.org/10.1007/s00285-023-01924-6). The equality criterion and decomposition
through the entire upstream history are derived here. -/
theorem IsUpstreamCountLimit.varianceToMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ → ℝ≥0} {G : ℝ} {ρ : Measure ℕ}
    (h : IsUpstreamCountLimit P F G ρ) (hG : 0 < G)
    (hi : ∀ᵐ ω ∂P, IntegrableOn (fun s => F ω s * exp (G * s)) (Iic 0))
    (hL : MemLp (fun ω => pastIntensity (F ω) G) 2 P) (hpos : 0 < ∫ n : ℕ, (n : ℝ) ∂ρ) :
    let L := fun ω => pastIntensity (F ω) G
    let W := (Nat.cast : ℕ → ℝ)
    (∫ n, W n ∂ρ) = (∫ ω, L ω ∂P) ∧ Var[W; ρ] = (∫ n, W n ∂ρ) + Var[L; P] ∧
      1 ≤ Var[W; ρ] / (∫ n, W n ∂ρ) ∧
      (Var[W; ρ] / (∫ n, W n ∂ρ) = 1 ↔ ∃ c : ℝ, L =ᵐ[P] fun _ => c) := by
  let L := fun ω => pastIntensity (F ω) G
  let ν := P.map L
  let W := (Nat.cast : ℕ → ℝ)
  change (∫ n, W n ∂ρ) = (∫ ω, L ω ∂P) ∧ _
  have hm : AEMeasurable L P := hL.aemeasurable
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (P.map L))
  have hν : MemLp id 2 ν := (memLp_map_measure_iff aestronglyMeasurable_id hm).2 hL
  have hn : ∀ᵐ r ∂ν, 0 ≤ r := (ae_map_iff hm measurableSet_Ici).2 <|
    ae_of_all _ (fun ω => integral_nonneg (fun s => mul_nonneg (F ω s).coe_nonneg (exp_pos _).le))
  have : IsProbabilityMeasure ρ := h.1
  have hval n : ρ.real {n} = poissonMixtureReal ν n := by
    change (ρ {n}).toReal = poissonMixtureReal ν n
    rw [h.mixedPoisson hG hi hm n, ENNReal.toReal_ofReal (poissonMixtureReal_nonneg hn n)]
  have hs := hasSum_sq_poissonMixtureReal hn hν.integrable_sq
  have hW2 : Integrable (fun n => W n ^ 2) ρ := by
    nth_rw 1 [← Measure.sum_smul_dirac ρ]
    apply integrable_sum_dirac (fun n => measure_ne_top ρ {n})
    apply hs.summable.congr
    intro n
    change (n : ℝ) ^ 2 * poissonMixtureReal ν n = ρ.real {n} * ‖(n : ℝ) ^ 2‖
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ)), mul_comm]
  have hW : MemLp W 2 ρ := (memLp_two_iff_integrable_sq .of_discrete).2 hW2
  have hmap : (∫ r, r ∂ν) = ∫ ω, L ω ∂P := integral_map hm aestronglyMeasurable_id
  have hmap₂ : (∫ r, r ^ 2 ∂ν) = ∫ ω, L ω ^ 2 ∂P :=
    integral_map (f := fun r : ℝ => r ^ 2) hm (by fun_prop)
  have hmean : (∫ n, W n ∂ρ) = ∫ ω, L ω ∂P := by
    rw [integral_countable (hW.integrable one_le_two), ← hmap]
    simpa only [smul_eq_mul, hval, mul_comm, W] using
      (hasSum_mul_poissonMixtureReal hn (hν.integrable one_le_two)).tsum_eq
  have hvar : Var[W; ρ] = (∫ n, W n ∂ρ) + Var[L; P] := by
    rw [variance_eq_sub hW, variance_eq_sub hL]
    simp only [Pi.pow_apply]
    rw [integral_countable hW2, hmean]
    have hsecond := hs.tsum_eq
    rw [hmap, hmap₂] at hsecond
    simp only [smul_eq_mul, hval, mul_comm, W] at hsecond ⊢
    linarith
  refine ⟨hmean, hvar, (one_le_div hpos).2 (by linarith [variance_nonneg L P]), ?_⟩
  change Var[W; ρ] / (∫ n, W n ∂ρ) = 1 ↔ _
  rw [div_eq_one_iff_eq hpos.ne', hvar, add_eq_left]
  constructor
  · exact fun hz => ⟨_, ae_eq_integral_of_variance_eq_zero hL hz⟩
  · rintro ⟨c, hc⟩
    rw [variance_congr hc, variance_eq_integral aemeasurable_const]
    simp

/-- With zero synthesis and zero degradation the one-gene generator vanishes at every count,
so the point mass at one is stationary despite having positive mean one and variance zero.
Thus a merely constant, possibly zero degradation rate does not imply the VMR bound for an
arbitrary stationary law.

Sources: boundary case derived here from Wang and He (2023), §5.1, Eq. (3); the proof of
Proposition 2 in §5.2 uses `1/G` in Eq. (12) (https://doi.org/10.1007/s00285-023-01924-6). -/
theorem frozenCount_counterexample :
    let ρ := Measure.dirac (1 : ℕ)
    (∀ n, immigrationDeathFlow 0 0 (fun j => ρ.real {j}) n = 0) ∧
      (∫ n : ℕ, (n : ℝ) ∂ρ) = 1 ∧ Var[(Nat.cast : ℕ → ℝ); ρ] / (∫ n : ℕ, (n : ℝ) ∂ρ) = 0 := by
  refine ⟨fun n => ?_, by simp, ?_⟩
  · cases n <;> simp [immigrationDeathFlow]
  · simp [variance_eq_integral (μ := Measure.dirac (1 : ℕ)) (X := (Nat.cast : ℕ → ℝ))
      (.of_discrete)]

end Biology.GeneExpression
