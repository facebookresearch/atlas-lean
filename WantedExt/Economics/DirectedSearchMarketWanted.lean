/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace WantedExt.Economics.DirectedSearchMarketWanted

abbrev ApplicationProfile (N : ℕ) := (Fin N → unitInterval) × Fin N

structure MarketData (N : ℕ) where
  workers : Measure ℝ
  firms : Measure ℝ
  wage : ℝ → unitInterval
  strategy : (ℝ → unitInterval) → ProbabilityMeasure (Fin N → ℝ)
  queue : unitInterval → ℝ≥0
  arrivals : unitInterval → ProbabilityMeasure ℕ
  selection : (n : ℕ) → Measure (Fin n)
  q : unitInterval → unitInterval
  p : unitInterval → unitInterval
  offers : (Fin N → unitInterval) → ProbabilityMeasure (Fin N → Bool)
  acceptance : (Fin N → unitInterval) → (Fin N → Bool) → Measure (Fin N)
  applicantProfile : unitInterval → ProbabilityMeasure (ApplicationProfile N)
  chosenApplicant : unitInterval → ProbabilityMeasure (ApplicationProfile N × (Fin N → Bool))
  output : ℝ
  workerPayoff : unitInterval → ℝ
  firmPayoff : unitInterval → ℝ
  utility : (Fin N → unitInterval) → ℝ
  psi : unitInterval → unitInterval
  profit : unitInterval → ℝ

def postedWages (N : ℕ) (M : MarketData N) : Set unitInterval :=
  {w | ∃ f ∈ Icc (0 : ℝ) 1, M.wage f = w}

def bestOffers (N : ℕ) (a : Fin N → unitInterval) (o : Fin N → Bool) : Set (Fin N) :=
  {k | o k = true ∧ ∀ l, o l = true → a l ≤ a k}

def acceptedPayoff (N : ℕ) (M : MarketData N)
    (a : Fin N → unitInterval) (o : Fin N → Bool) : ℝ :=
  ∫ k, M.workerPayoff (a k) ∂M.acceptance a o

def otherOfferLaw (N : ℕ) (M : MarketData N) (t : ApplicationProfile N) :
    Measure (Fin N → Bool) :=
  Measure.pi (fun k => bernoulliMeasure true false
    (if k = t.2 then 1 else M.p (t.1 k)))

structure IsDirectedSearchMarket (b : ℝ) (N : ℕ) (M : MarketData N) : Prop where
  worker_population : M.workers = volume.restrict (Icc 0 b)
  firm_population : M.firms = volume.restrict (Icc (0 : ℝ) 1)
  measurable_wages : Measurable M.wage
  applications_to_firms : ∀ σ : ℝ → unitInterval,
    ∀ᵐ a ∂(M.strategy σ : Measure (Fin N → ℝ)), ∀ k, a k ∈ Icc (0 : ℝ) 1
  anonymous_strategy : ∀ (σ : ℝ → unitInterval) (e : ℝ ≃ ℝ),
    Measurable σ → Measurable e → Measurable e.symm →
    MeasurePreserving e M.firms M.firms →
    (M.strategy (σ ∘ e.symm) : Measure (Fin N → ℝ)) =
      (M.strategy σ : Measure (Fin N → ℝ)).map (fun a k => e (a k))
  integrable_queues : Integrable (fun f => (M.queue (M.wage f) : ℝ)) M.firms
  application_flow : ∀ s : Set ℝ, MeasurableSet s →
    (∫ f in s, (M.queue (M.wage f) : ℝ) ∂M.firms) =
      b * ∫ a, (∑ k : Fin N, s.indicator (fun _ => (1 : ℝ)) (a k))
        ∂(M.strategy M.wage : Measure (Fin N → ℝ))
  measurable_profiles : ∀ s : Set (ApplicationProfile N), MeasurableSet s →
    Measurable (fun w => (M.applicantProfile w : Measure (ApplicationProfile N)) s)
  marked_application_flow : ∀ s : Set (ℝ × ApplicationProfile N), MeasurableSet s →
    b * (∫ a, (∑ k : Fin N,
      s.indicator (fun _ => (1 : ℝ)) (a k, (fun l => M.wage (a l)), k))
        ∂(M.strategy M.wage : Measure (Fin N → ℝ))) =
      ∫ f, (M.queue (M.wage f) : ℝ) *
        (∫ t, s.indicator (fun _ => (1 : ℝ)) (f, t)
          ∂(M.applicantProfile (M.wage f) : Measure (ApplicationProfile N))) ∂M.firms
  poisson_arrivals : ∀ w ∈ postedWages N M,
    HasLaw id (poissonMeasure (M.queue w)) (M.arrivals w : Measure ℕ)
  uniform_selection : ∀ n, M.selection n = uniformOn (univ : Set (Fin n))
  applicant_probability : ∀ w ∈ postedWages N M,
    (M.q w : ℝ) = (M.arrivals w : Measure ℕ).real {n | 0 < n}
  applicant_formula : ∀ w ∈ postedWages N M,
    (M.q w : ℝ) = 1 - Real.exp (-(M.queue w : ℝ))
  tagged_offer_probability : ∀ w ∈ postedWages N M,
    (M.p w : ℝ) = ∫ n : ℕ, (M.selection (n + 1)).real {(0 : Fin (n + 1))}
      ∂(M.arrivals w : Measure ℕ)
  offer_formula : ∀ w ∈ postedWages N M,
    (M.p w : ℝ) = if M.queue w = 0 then 1
      else (1 - Real.exp (-(M.queue w : ℝ))) / (M.queue w : ℝ)
  offer_laws : ∀ a : Fin N → unitInterval, (∀ k, a k ∈ postedWages N M) →
    ∀ k, HasLaw (fun o => o k) (bernoulliMeasure true false (M.p (a k)))
      (M.offers a : Measure (Fin N → Bool))
  independent_offers : ∀ a : Fin N → unitInterval, (∀ k, a k ∈ postedWages N M) →
    iIndepFun (fun k (o : Fin N → Bool) => o k) (M.offers a : Measure (Fin N → Bool))
  highest_wage_acceptance : ∀ a o, M.acceptance a o = uniformOn (bestOffers N a o)
  match_output : M.output = 1
  worker_payoff : ∀ w, M.workerPayoff w = (w : ℝ)
  firm_payoff : ∀ w, M.firmPayoff w = 1 - (w : ℝ)
  expected_utility : ∀ a : Fin N → unitInterval, (∀ k, a k ∈ postedWages N M) →
    M.utility a = ∫ o, acceptedPayoff N M a o ∂(M.offers a : Measure (Fin N → Bool))
  ordered_utility_formula : ∀ a : Fin N → unitInterval,
    (∀ k, a k ∈ postedWages N M) → Monotone a →
    M.utility a = ∑ k : Fin N, (M.p (a k) : ℝ) * (a k : ℝ) *
      ∏ l ∈ Finset.univ.filter (fun l : Fin N => k < l), (1 - (M.p (a l) : ℝ))
  applicant_profile_support : ∀ w ∈ postedWages N M,
    ∀ᵐ t ∂(M.applicantProfile w : Measure (ApplicationProfile N)),
      t.1 t.2 = w ∧ ∀ k, t.1 k ∈ postedWages N M
  chosen_applicant_law : ∀ w ∈ postedWages N M,
    ∀ s : Set (ApplicationProfile N × (Fin N → Bool)), MeasurableSet s →
      (M.chosenApplicant w : Measure (ApplicationProfile N × (Fin N → Bool))).real s =
        ∫ t, (otherOfferLaw N M t).real {o | (t, o) ∈ s}
          ∂(M.applicantProfile w : Measure (ApplicationProfile N))
  rejection_probability : ∀ w ∈ postedWages N M,
    (M.psi w : ℝ) = ∫ t, (M.acceptance t.1.1 t.2).real {k | k ≠ t.1.2}
      ∂(M.chosenApplicant w : Measure (ApplicationProfile N × (Fin N → Bool)))
  profit_formula : ∀ w ∈ postedWages N M,
    M.profit w = (M.q w : ℝ) * (1 - (M.psi w : ℝ)) * (1 - (w : ℝ))

/-- **Directed search market with several applications per worker.** The type of markets is
exactly the subtype of `MarketData N` satisfying the following conditions. A market consists of
workers with Lebesgue measure on `[0,b]` and firms with Lebesgue measure on `[0,1]`, each
offering one job, a measurable posted wage profile in `[0,1]`, and one common mixed strategy
for `N` applications to firm labels. The strategy observes the wage profile and is invariant
under measurable relabelings preserving the firm population. Application flow into each
measurable set of firms equals its integrated queue length; total worker mass is `b`. The
measurable applicant-profile law records the complete application wage vector and the index
of the application to the selecting firm. Its queue-weighted measure on firms and profiles
equals the marked application flow from the common strategy; thus it is the conditional
profile law of an incoming, uniformly selected applicant.

At posted wages, arrivals have Poisson law with mean `λ(w)`, selection from `n` applicants is
uniform on `Fin n` (zero measure when `n = 0`), and
`q(w) = 1 - exp(-λ(w))`. A tagged applicant faces this Poisson number of other applicants,
so its offer probability averages the chance of selecting label zero among `n + 1` applicants.
For `λ(w) > 0`, `p(w) = (1 - exp(-λ(w))) / λ(w)`; at zero queue we explicitly extend this by
`p(w) = 1`, the sole tagged applicant convention. This extension makes the displayed quotient
precise and is not an assertion about the manuscript's treatment of zero queues.

Offer indicators have independent Bernoulli laws. Acceptance is uniform among offered
applications with maximal wage, and is zero measure when there are no offers. Match output is
`1`, with payoffs `w` and `1-w`. Expected worker payoff is the integral of accepted wage; for
ordered application wages it is `∑ k, p(wₖ) wₖ ∏ l > k, (1-p(wₗ))`. The chosen-applicant law
is obtained from this profile law by forcing the selecting firm's offer and drawing all other
offers independently with their Bernoulli probabilities `p`. It is conditional on the firm
having selected an applicant; `ψ(w)` is its probability of accepting another application under
the same acceptance rule. Profit is `q(w) (1-ψ(w)) (1-w)`.
These are defining consistency conditions, not an equilibrium or existence assertion.
Queue laws and formulas are required only at posted wages.

Source: M. Galenianos and P. Kircher, "Directed search with multiple job applications",
Journal of Economic Theory 144(2), 445–471 (2009),
https://doi.org/10.1016/j.jet.2008.06.007; accepted manuscript,
https://researchonline.lse.ac.uk/id/eprint/29702/, Section 2, equations (1)–(4).
The noise-firm construction and the equilibrium notion of Definition 2.1 are outside this
definition's scope. -/
def_wanted DirectedSearchMarket (b : ℝ) (_hb : 0 < b) (N : ℕ) (_hN : 1 ≤ N) :
  {T : Type // T = {M : MarketData N // IsDirectedSearchMarket b N M}}

end WantedExt.Economics.DirectedSearchMarketWanted
