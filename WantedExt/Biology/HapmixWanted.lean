/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.PopulationStructure.LiStephens
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# HAPMIX local-ancestry hidden Markov model

A planned statement of the marked Poisson construction, reversible transition kernels,
posterior ancestry inference and diploid ancestry-relative phasing.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.HapmixWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

/-- The nine HAPMIX parameters; rates and genetic distances use Morgans. -/
structure Parameters where
  T : ℝ≥0
  μ₁ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  ρ₁ : ℝ≥0
  ρ₂ : ℝ≥0
  θ₁ : ℝ
  θ₂ : ℝ
  θ₃ : ℝ

/-- Probability bounds; the nonnegative rate types also allow zero rates. -/
def Valid (p : Parameters) : Prop :=
  p.μ₁ ∈ Set.Icc 0 1 ∧ p.p₁ ∈ Set.Icc 0 1 ∧ p.p₂ ∈ Set.Icc 0 1 ∧
    p.θ₁ ∈ Set.Icc 0 1 ∧ p.θ₂ ∈ Set.Icc 0 1 ∧ p.θ₃ ∈ Set.Icc 0 1

/-- `false` denotes population 1 and `true` population 2. -/
def ancestryWeight (p : Parameters) (i : Bool) : ℝ := if i then 1 - p.μ₁ else p.μ₁

def miscopy (p : Parameters) (i : Bool) : ℝ := if i then p.p₂ else p.p₁

def copyRate (p : Parameters) (i : Bool) : ℝ≥0 := if i then p.ρ₂ else p.ρ₁

/-- The sum tag is the copied panel `j`, and its payload is the haplotype `k`. -/
abbrev Copy (n₁ n₂ : ℕ) := Fin n₁ ⊕ Fin n₂

/-- An ancestry together with the tagged copied haplotype encodes `(i,j,k)`. -/
abbrev State (n₁ n₂ : ℕ) := Bool × Copy n₁ n₂

def copiedPanel (n₁ n₂ : ℕ) : Copy n₁ n₂ → Bool
  | .inl _ => false
  | .inr _ => true

/-- Panel-choice probability followed by uniform choice within that panel. -/
noncomputable def copyWeight (p : Parameters) (n₁ n₂ : ℕ) (i : Bool)
    (c : Copy n₁ n₂) : ℝ :=
  (if copiedPanel n₁ n₂ c = i then 1 - miscopy p i else miscopy p i) /
    (match c with | .inl _ => (n₁ : ℝ) | .inr _ => (n₂ : ℝ))

noncomputable def initial (p : Parameters) (n₁ n₂ : ℕ) (u : State n₁ n₂) : ℝ :=
  ancestryWeight p u.1 * copyWeight p n₁ n₂ u.1 u.2

/-- A breakpoint redraws both ancestry and the segment's initial copy, even when the
ancestry label is unchanged. Rates are converted to interval probabilities by exponentiation. -/
noncomputable def transition (p : Parameters) (n₁ n₂ : ℕ) (d : ℝ≥0)
    (u v : State n₁ n₂) : ℝ :=
  (1 - Real.exp (-(p.T : ℝ) * d)) * initial p n₁ n₂ v +
    Real.exp (-(p.T : ℝ) * d) * (if u.1 = v.1 then
      (1 - Real.exp (-(copyRate p u.1 : ℝ) * d)) * copyWeight p n₁ n₂ u.1 v.2 +
        Real.exp (-(copyRate p u.1 : ℝ) * d) * (if u.2 = v.2 then 1 else 0)
      else 0)

/-- The shared miscopying error is used precisely when ancestry and copied panel differ. -/
def errorRate (p : Parameters) (n₁ n₂ : ℕ) (u : State n₁ n₂) : ℝ :=
  if copiedPanel n₁ n₂ u.2 = u.1 then (if u.1 then p.θ₂ else p.θ₁) else p.θ₃

/-- Li–Stephens emissions conditional on a fixed, phased reference-panel column. -/
noncomputable def emission (p : Parameters) (n₁ n₂ : ℕ)
    (column : Copy n₁ n₂ → Bool) (u : State n₁ n₂) (a : Bool) : ℝ :=
  match u.2 with
  | .inl k => (Cslib.Bioinformatics.PopulationStructure.LiStephens.hmm
      (A := Bool) n₁ (0 : ℝ) (errorRate p n₁ n₂ u)).emit k
        (fun k' => column (.inl k'), a)
  | .inr k => (Cslib.Bioinformatics.PopulationStructure.LiStephens.hmm
      (A := Bool) n₂ (0 : ℝ) (errorRate p n₁ n₂ u)).emit k
        (fun k' => column (.inr k'), a)

/-- A finite atomic law. Probability interpretations below require normalized,
nonnegative weights; `ENNReal.ofReal` remains total outside that domain. -/
noncomputable def atomicLaw (A : Type*) [Fintype A] [MeasurableSpace A]
    (w : A → ℝ) : Measure A := ∑ a, ENNReal.ofReal (w a) • Measure.dirac a

/-- Prior path weights for `t + 1` sites and their `t` possibly unequal transitions. -/
noncomputable def priorWeight (A : Type*) (t : ℕ) (π : A → ℝ)
    (K : Fin t → A → A → ℝ) (z : Fin (t + 1) → A) : ℝ :=
  π (z 0) * ∏ s : Fin t, K s (z s.castSucc) (z s.succ)

noncomputable def jointWeight (A O : Type*) (t : ℕ) (π : A → ℝ)
    (K : Fin t → A → A → ℝ) (e : Fin (t + 1) → A → O → ℝ)
    (x : Fin (t + 1) → O) (z : Fin (t + 1) → A) : ℝ :=
  priorWeight A t π K z * ∏ s, e s (z s) (x s)

/-- Sampling is of an entire finite path from one uniform random input. -/
def JointlySamplable (A : Type*) [MeasurableSpace A] (P : Measure A) : Prop :=
  ∃ draw : unitInterval → A, Measurable draw ∧ HasLaw draw P volume

/-- Normalized weights, detailed balance and the transition-semigroup law. -/
def Reversible (A : Type*) [Fintype A] [DecidableEq A] (π : A → ℝ)
    (K : ℝ≥0 → A → A → ℝ) : Prop :=
  (∀ u, 0 ≤ π u) ∧ (∑ u, π u) = 1 ∧
    (∀ d u v, 0 ≤ K d u v) ∧ (∀ d u, (∑ v, K d u v) = 1) ∧
    (∀ d u v, π u * K d u v = π v * K d v u) ∧
    (∀ u v, K 0 u v = if u = v then 1 else 0) ∧
    (∀ d d' u v, K (d + d') u v = ∑ w, K d u w * K d' w v)

/-- Forward–backward recurrences and their posterior pushforward through a state statistic.
The positive-evidence condition excludes totalized division at impossible observations. -/
def ForwardBackward (A O B : Type*) [Fintype A] [MeasurableSpace A]
    [Fintype B] [MeasurableSpace B] [DecidableEq B] (t : ℕ) (π : A → ℝ)
    (K : Fin t → A → A → ℝ) (e : Fin (t + 1) → A → O → ℝ) (stat : A → B) : Prop :=
  ∀ x : Fin (t + 1) → O,
    let w := jointWeight A O t π K e x
    let L := ∑ z, w z
    0 < L →
      ∃ α β : Fin (t + 1) → A → ℝ,
        (∀ u, α 0 u = π u * e 0 u (x 0)) ∧
        (∀ s u, α s.succ u = (∑ v, α s.castSucc v * K s v u) * e s.succ u (x s.succ)) ∧
        (∀ u, β (Fin.last t) u = 1) ∧
        (∀ s u, β s.castSucc u = ∑ v, K s u v * e s.succ v (x s.succ) * β s.succ v) ∧
        (∀ s, (∑ u, α s u * β s u) = L) ∧
        IsProbabilityMeasure (atomicLaw _ (fun z => w z / L)) ∧
        (∀ s, Measure.map (fun z => stat (z s)) (atomicLaw _ (fun z => w z / L)) =
          atomicLaw B (fun b => (∑ u, if stat u = b then α s u * β s u else 0) / L)) ∧
        JointlySamplable _ (atomicLaw _ (fun z => w z / L))

/-- Independent clock arrays, segment ancestry marks and copy marks. -/
abbrev Noise (n₁ n₂ : ℕ) := (ℕ → ℝ) ×
  (((ℕ × Bool × ℕ) → ℝ) × ((ℕ → Bool) × ((ℕ × Bool × ℕ) → Copy n₁ n₂)))

/-- Zero-rate clocks are unused; otherwise interarrivals have the exponential law. -/
noncomputable def clockLaw (r : ℝ≥0) : Measure ℝ :=
  if r = 0 then Measure.dirac 1 else expMeasure r

noncomputable def ancestryCount (p : Parameters) (n₁ n₂ : ℕ) (d : ℝ≥0)
    (ω : Noise n₁ n₂) : ℕ :=
  if p.T = 0 then 0 else PoissonProcess.count (fun k ω => ω.1 k) d ω

noncomputable def copyCount (p : Parameters) (n₁ n₂ a : ℕ) (i : Bool) (d : ℝ≥0)
    (ω : Noise n₁ n₂) : ℕ :=
  if copyRate p i = 0 then 0 else
    PoissonProcess.count (fun k ω => ω.2.1 (a, i, k)) d ω

/-- State at genetic position `d`; copy clocks restart at each ancestry breakpoint. -/
noncomputable def hiddenAt (p : Parameters) (n₁ n₂ : ℕ) (d : ℝ≥0)
    (ω : Noise n₁ n₂) : State n₁ n₂ :=
  let a := ancestryCount p n₁ n₂ d ω
  let i := ω.2.2.1 a
  let elapsed := Real.toNNReal ((d : ℝ) -
    PoissonProcess.arrivalTime (fun k ω => ω.1 k) a ω)
  (i, ω.2.2.2 (a, i, copyCount p n₁ n₂ a i elapsed ω))

/-- Full marked-process independence, including independence of marks from entire clock arrays. -/
def MarkedPoisson (p : Parameters) (n₁ n₂ : ℕ) (P : Measure (Noise n₁ n₂)) : Prop :=
  IsProbabilityMeasure P ∧
    iIndepFun (fun k ω => ω.1 k) P ∧
    (∀ k, HasLaw (fun ω => ω.1 k) (clockLaw p.T) P) ∧
    iIndepFun (fun q ω => ω.2.1 q) P ∧
    (∀ q, HasLaw (fun ω => ω.2.1 q) (clockLaw (copyRate p q.2.1)) P) ∧
    iIndepFun (fun a ω => ω.2.2.1 a) P ∧
    (∀ a, HasLaw (fun ω => ω.2.2.1 a) (atomicLaw Bool (ancestryWeight p)) P) ∧
    iIndepFun (fun q ω => ω.2.2.2 q) P ∧
    (∀ q, HasLaw (fun ω => ω.2.2.2 q) (atomicLaw _ (copyWeight p n₁ n₂ q.2.1)) P) ∧
    IndepFun (fun ω => ω.1) (fun ω => ω.2) P ∧
    IndepFun (fun ω => ω.2.1) (fun ω => ω.2.2) P ∧
    IndepFun (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) P ∧
    IsPoissonProcess (ancestryCount p n₁ n₂) p.T P ∧
    (∀ a i, IsPoissonProcess (copyCount p n₁ n₂ a i) (copyRate p i) P)

/-- Site coordinates measured from the first site, which is at zero Morgans. -/
noncomputable def position (t : ℕ) (r : Fin t → ℝ≥0) (s : Fin (t + 1)) : ℝ≥0 :=
  ∑ a : Fin t, if a.val < s.val then r a else 0

/-- Sum of two biallelic emissions, or two ancestry indicators. -/
def alleleSum (a b : Bool) : Fin 3 :=
  ⟨a.toNat + b.toNat, by cases a <;> cases b <;> decide⟩

def ancestryCopies (n₁ n₂ : ℕ) (i : Bool) (u : State n₁ n₂ × State n₁ n₂) : Fin 3 :=
  alleleSum (u.1.1 == i) (u.2.1 == i)

noncomputable def diploidInitial (p : Parameters) (n₁ n₂ : ℕ)
    (u : State n₁ n₂ × State n₁ n₂) : ℝ :=
  initial p n₁ n₂ u.1 * initial p n₁ n₂ u.2

/-- The two haploid transitions are independent before observing a genotype. -/
noncomputable def diploidTransition (p : Parameters) (n₁ n₂ : ℕ) (d : ℝ≥0)
    (u v : State n₁ n₂ × State n₁ n₂) : ℝ :=
  transition p n₁ n₂ d u.1 v.1 * transition p n₁ n₂ d u.2 v.2

noncomputable def diploidEmission (p : Parameters) (n₁ n₂ : ℕ)
    (column : Copy n₁ n₂ → Bool) (u : State n₁ n₂ × State n₁ n₂) (g : Fin 3) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, if alleleSum a b = g then
    emission p n₁ n₂ column u.1 a * emission p n₁ n₂ column u.2 b else 0

/-- Ordered hidden paths and ordered alleles retain the association of phase with ancestry. -/
abbrev Phase (n₁ n₂ t : ℕ) := (Fin (t + 1) → State n₁ n₂ × State n₁ n₂) ×
  ((Fin (t + 1) → Bool) × (Fin (t + 1) → Bool))

noncomputable def phaseWeight (p : Parameters) (n₁ n₂ t : ℕ)
    (panel : Copy n₁ n₂ → Fin (t + 1) → Bool) (r : Fin t → ℝ≥0)
    (g : Fin (t + 1) → Fin 3) (q : Phase n₁ n₂ t) : ℝ :=
  priorWeight _ t (diploidInitial p n₁ n₂) (fun s => diploidTransition p n₁ n₂ (r s)) q.1 *
    ∏ s, if alleleSum (q.2.1 s) (q.2.2 s) = g s then
      emission p n₁ n₂ (fun c => panel c s) (q.1 s).1 (q.2.1 s) *
        emission p n₁ n₂ (fun c => panel c s) (q.1 s).2 (q.2.2 s) else 0

/-- The marked construction realizes the haploid chain and two independent diploid priors
at every finite set of sites, allowing arbitrary nonnegative adjacent distances. -/
def ProcessLaw (p : Parameters) (n₁ n₂ : ℕ) (P : Measure (Noise n₁ n₂)) : Prop :=
  ∀ (t : ℕ) (r : Fin t → ℝ≥0),
    HasLaw (fun ω s => hiddenAt p n₁ n₂ (position t r s) ω)
      (atomicLaw _ (priorWeight _ t (initial p n₁ n₂) (fun s => transition p n₁ n₂ (r s)))) P ∧
    IndepFun (fun ω : Noise n₁ n₂ × Noise n₁ n₂ =>
      fun s => hiddenAt p n₁ n₂ (position t r s) ω.1)
      (fun ω => fun s => hiddenAt p n₁ n₂ (position t r s) ω.2) (P.prod P) ∧
    HasLaw (fun ω s => (hiddenAt p n₁ n₂ (position t r s) ω.1,
      hiddenAt p n₁ n₂ (position t r s) ω.2))
      (atomicLaw _ (priorWeight _ t (diploidInitial p n₁ n₂)
        (fun s => diploidTransition p n₁ n₂ (r s)))) (P.prod P)

/-- Genotype conditioning preserves a joint law of hidden paths and ordered alleles;
its hidden-path marginal is the diploid HMM posterior. -/
def Phasing (p : Parameters) (n₁ n₂ t : ℕ)
    (panel : Copy n₁ n₂ → Fin (t + 1) → Bool) (r : Fin t → ℝ≥0) : Prop :=
  ∀ g : Fin (t + 1) → Fin 3,
    let w := jointWeight _ _ t (diploidInitial p n₁ n₂)
      (fun s => diploidTransition p n₁ n₂ (r s))
      (fun s => diploidEmission p n₁ n₂ (fun c => panel c s)) g
    let L := ∑ z, w z
    0 < L →
      (∑ q, phaseWeight p n₁ n₂ t panel r g q) = L ∧
      IsProbabilityMeasure (atomicLaw _ (fun q => phaseWeight p n₁ n₂ t panel r g q / L)) ∧
      Measure.map Prod.fst (atomicLaw _ (fun q => phaseWeight p n₁ n₂ t panel r g q / L)) =
        atomicLaw _ (fun z => w z / L) ∧
      (∀ᵐ q ∂atomicLaw _ (fun q => phaseWeight p n₁ n₂ t panel r g q / L),
        ∀ s, alleleSum (q.2.1 s) (q.2.2 s) = g s) ∧
      JointlySamplable _ (atomicLaw _ (fun q => phaseWeight p n₁ n₂ t panel r g q / L))

/-- **HAPMIX local-ancestry hidden Markov model.** For two nonempty phased biallelic
reference panels and the nine valid parameters, the independently marked rate-`T` ancestry
breakpoints and rate-`ρᵢ` within-segment copy breakpoints realize the reversible chain of
`2(n₁+n₂)` triples `(i,j,k)` specified above. Segment labels are independent draws with
`μ₂ = 1 - μ₁`; a breakpoint can redraw the same ancestry, so counts include such redraws.
Copy marks choose the matching panel with probability `1-pᵢ`, the other with `pᵢ`, uniformly
within that panel. At each site the copied allele matches with probability `1-θ` and differs
with `θ`, using `θᵢ` for matching ancestry/panel and shared `θ₃` for miscopying.

Forward–backward gives ancestry posteriors and permits joint posterior path sampling.
Two independent haploid priors emit unphased genotypes by summing their alleles, giving
posteriors for 0, 1 or 2 copies of either ancestry and a joint ancestry-relative phase law.
Independence is required before genotype conditioning. Sites number `t+1`, and `r` lists
all `t` adjacent distances in Morgans. Nonempty panels, probability bounds and positive
evidence for posterior claims make the probability interpretations well-defined; zero rates
are allowed, with their unused clocks assigned a point mass.

Source: A. L. Price et al., "Sensitive detection of chromosomal segments of distinct ancestry
in admixed populations", PLoS Genetics 5 (2009), e1000519, Methods equations (0.1)–(0.3)
and "Diploid genotype data from the admixed population",
https://doi.org/10.1371/journal.pgen.1000519. -/
public theorem_wanted hapmix_localAncestry (p : Parameters) (n₁ n₂ : ℕ)
    (hparams : Valid p) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
  Fintype.card (State n₁ n₂) = 2 * (n₁ + n₂) ∧
    Reversible _ (initial p n₁ n₂) (transition p n₁ n₂) ∧
    (∀ column u a, 0 ≤ emission p n₁ n₂ column u a) ∧
    (∀ column u, (∑ a : Bool, emission p n₁ n₂ column u a) = 1) ∧
    (∃ P : Measure (Noise n₁ n₂), MarkedPoisson p n₁ n₂ P ∧ ProcessLaw p n₁ n₂ P) ∧
    (∀ (t : ℕ) (panel : Copy n₁ n₂ → Fin (t + 1) → Bool) (r : Fin t → ℝ≥0),
      ForwardBackward (State n₁ n₂) Bool Bool t (initial p n₁ n₂)
        (fun s => transition p n₁ n₂ (r s))
        (fun s => emission p n₁ n₂ (fun c => panel c s)) Prod.fst ∧
      (∀ i : Bool, ForwardBackward (State n₁ n₂ × State n₁ n₂) (Fin 3) (Fin 3) t
        (diploidInitial p n₁ n₂) (fun s => diploidTransition p n₁ n₂ (r s))
        (fun s => diploidEmission p n₁ n₂ (fun c => panel c s)) (ancestryCopies n₁ n₂ i)) ∧
      (∀ s u, (∑ g : Fin 3, diploidEmission p n₁ n₂ (fun c => panel c s) u g) = 1) ∧
      Phasing p n₁ n₂ t panel r)

end WantedExt.Biology.HapmixWanted
