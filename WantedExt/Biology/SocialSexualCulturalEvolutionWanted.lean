/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Social, sexual and cultural evolution

Formal target statements for seven theorems of social, sexual and cultural evolution:

1. **Charlesworth's weak-selection theorem (1970, 1994):** in a diploid age-structured population,
   the reproductive-value-weighted allele frequencies change by `p̃ᵢ (rᵢ - r̄) + O(ε²)` per unit
   time, where the `rᵢⱼ` are genotypic Euler–Lotka intrinsic rates.
2. **Hamilton's local-mate-competition theorem (1967):** the unique uninvadable proportion of sons
   with `n` diploid foundresses per patch is `(n - 1) / (2n)`; under haplodiploidy the singular
   sex ratio is `(n - 1)(2n - 1) / (n (4n - 1))` (Taylor and Bulmer 1980).
3. **Kirkpatrick's line of equilibria (1982):** the polymorphic equilibria of the haploid two-locus
   sexual-selection model lie on a straight line in the preference-trait frequency plane, which is
   nonempty when `a (1 - s) > 1`.
4. **Grafen's handicap theorem (1990):** under the single-crossing condition an honest signalling
   equilibrium exists, and every differentiable honest equilibrium satisfies the local
   incentive-compatibility equation and has strictly costly signals.
5. **Taylor's cancellation theorem (1992):** in the infinite-island model with local density
   regulation, the inclusive-fitness effect of altruism is `-c (1 - F) / f̄`, so altruism is
   favoured iff `c < 0`, whatever the benefit `b` and the dispersal rate `d`.
6. **Cavalli-Sforza and Feldman's threshold theorem (1981):** for vertical and oblique transmission
   of a dichotomous cultural trait with viability selection, the invasion multipliers of the two
   pure states decide fixation, elimination or bistability; protected polymorphism is impossible.
7. **Shoval–Alon Pareto archetype theorem (2012):** with performances decreasing in a common
   Mahalanobis distance to task archetypes, the Pareto front is the convex hull of the archetypes.

Sources:
- B. Charlesworth, *Evolution in Age-Structured Populations*, 2nd ed., Cambridge University Press,
  1994; *Selection in populations with overlapping generations. I*, Theor. Popul. Biol. 1 (1970),
  352–370.
- W. D. Hamilton, *Extraordinary sex ratios*, Science 156 (1967), 477–488.
- P. D. Taylor and M. G. Bulmer, *Local mate competition and the sex ratio*, J. Theor. Biol. 86
  (1980), 409–419.
- M. Kirkpatrick, *Sexual selection and the evolution of female choice*, Evolution 36 (1982),
  1–12.
- A. Grafen, *Biological signals as handicaps*, J. Theor. Biol. 144 (1990), 517–546.
- P. D. Taylor, *Altruism in viscous populations: an inclusive fitness model*, Evol. Ecol. 6
  (1992), 352–356.
- P. D. Taylor and S. A. Frank, *How to make a kin selection model*, J. Theor. Biol. 180 (1996),
  27–37.
- L. L. Cavalli-Sforza and M. W. Feldman, *Cultural Transmission and Evolution: A Quantitative
  Approach*, Princeton University Press, 1981.
- O. Shoval, H. Sheftel, G. Shinar, Y. Hart, O. Ramote, A. Mayo, E. Dekel, K. Kavanagh and
  U. Alon, *Evolutionary trade-offs, Pareto optimality, and the geometry of phenotype space*,
  Science 336 (2012), 1157–1160.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.SocialSexualCulturalEvolutionWanted

/-! ## Charlesworth's weak-selection theorem in age-structured populations -/

/-- The Euler–Lotka characteristic sum `∑_{x=1}^{ω} e^{-r x} φ(x)` of a net-maternity schedule
`φ` (`φ x = l(x) m(x)`, survivorship to age `x` times fecundity at age `x`) whose last
reproductive age is `ω`. -/
noncomputable def eulerLotkaSum (ω : ℕ) (φ : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 ω, Real.exp (-(r * (x : ℝ))) * φ x

/-- The intrinsic rate of increase (Malthusian parameter) of a net-maternity schedule `φ`: a
chosen root `r` of the Euler–Lotka equation `eulerLotkaSum ω φ r = 1` (an arbitrary real when no
root exists). -/
noncomputable def intrinsicRate (ω : ℕ) (φ : ℕ → ℝ) : ℝ :=
  Classical.epsilon fun r => eulerLotkaSum ω φ r = 1

/-- `G` is a trajectory of Charlesworth's diploid age-structured renewal recursion with `n`
alleles, last reproductive age `ω` and net-maternity schedules `φ i j x` of the ordered genotypes
`ij`. Here `G t k` is the number of allele-`k` gametes forming the cohort born at time `t`; random
union of gametes produces `G t i * G t j / (2 * ∑ l, G t l)` diploid zygotes of ordered genotype
`ij`, and each parent of age `x` contributes `2 * φ i j x` gametes in total (as mother and father),
transmitting each of its two alleles with probability `1 / 2` (so the factors of `2` cancel). For
`t ≥ ω`,
`G t k = ∑_{x=1}^{ω} ∑ᵢ ∑ⱼ φ i j x * (G (t-x) i * G (t-x) j / ∑ₗ G (t-x) l) * ([i=k] + [j=k]) / 2`.
The values `G t` for `t < ω` are the initial cohorts. -/
def IsAgeStructuredRenewal (n ω : ℕ) (φ : Fin n → Fin n → ℕ → ℝ) (G : ℕ → Fin n → ℝ) : Prop :=
  ∀ t, ω ≤ t → ∀ k, G t k =
    ∑ x ∈ Finset.Icc 1 ω, ∑ i, ∑ j,
      φ i j x * (G (t - x) i * G (t - x) j / ∑ l, G (t - x) l) *
        ((if i = k then 1 else 0) + (if j = k then 1 else 0)) / 2

/-- Fisher's reproductive value, relative to a newborn, of a cohort born `a` time units ago in the
neutral population with net-maternity schedule `f` and intrinsic rate `r₀`:
`∑_{y=a+1}^{ω} e^{-r₀ (y - a)} f(y)`. -/
noncomputable def cohortReproductiveValue (ω : ℕ) (f : ℕ → ℝ) (r₀ : ℝ) (a : ℕ) : ℝ :=
  ∑ y ∈ Finset.Icc (a + 1) ω, Real.exp (-(r₀ * ((y : ℝ) - a))) * f y

/-- The reproductive-value-weighted frequency `p̃ₖ(t)` of allele `k`: the alleles of the cohorts
born at times `t, t - 1, …, t - ω + 1`, each weighted by `cohortReproductiveValue` computed from
the neutral schedule `f` and its intrinsic rate. -/
noncomputable def rvAlleleFrequency (n ω : ℕ) (f : ℕ → ℝ) (G : ℕ → Fin n → ℝ) (t : ℕ)
    (k : Fin n) : ℝ :=
  (∑ a ∈ Finset.range ω, cohortReproductiveValue ω f (intrinsicRate ω f) a * G (t - a) k) /
    ∑ a ∈ Finset.range ω,
      cohortReproductiveValue ω f (intrinsicRate ω f) a * ∑ l, G (t - a) l

/-- **Charlesworth's weak-selection theorem for age-structured populations** (Charlesworth 1970;
1994, Ch. 4). Let `f ≥ 0` be a neutral net-maternity schedule on ages `1, …, ω` whose
reproductive ages have greatest common divisor `1`, and let `α i j x = α j i x` be selection
coefficients, so that genotype `ij` has schedule `f x * (1 + ε * α i j x)`. Then:

1. (Euler–Lotka) every schedule `φ ≥ 0` that is positive at some age in `1, …, ω` satisfies
   `eulerLotkaSum ω φ (intrinsicRate ω φ) = 1`, and this root is the only one.
2. (Weak selection) there are `C > 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀)`, writing
   `rᵢⱼ = intrinsicRate ω (f · (1 + ε αᵢⱼ))`, every trajectory `G` of the renewal recursion whose
   initial cohorts carry every allele in positive number has, after some time `T`, reproductive-
   value-weighted allele frequencies `p̃` satisfying, for every allele `k` and time `t ≥ T`,
   `|p̃ₖ(t+1) - p̃ₖ(t) - p̃ₖ(t) (rₖ - r̄)| ≤ C ε²`, where `rₖ = ∑ⱼ p̃ⱼ(t) rₖⱼ` and
   `r̄ = ∑ᵢ ∑ⱼ p̃ᵢ(t) p̃ⱼ(t) rᵢⱼ`. -/
theorem_wanted charlesworth_weak_selection_age_structured
    (n ω : ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hprim : ((Finset.Icc 1 ω).filter fun x => 0 < f x).gcd id = 1)
    (α : Fin n → Fin n → ℕ → ℝ) (hsym : ∀ i j x, α i j x = α j i x) :
    (∀ φ : ℕ → ℝ, (∀ x, 0 ≤ φ x) → (∃ x ∈ Finset.Icc 1 ω, 0 < φ x) →
      eulerLotkaSum ω φ (intrinsicRate ω φ) = 1 ∧
        ∀ r : ℝ, eulerLotkaSum ω φ r = 1 → r = intrinsicRate ω φ) ∧
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let φ : Fin n → Fin n → ℕ → ℝ := fun i j x => f x * (1 + ε * α i j x)
      let r : Fin n → Fin n → ℝ := fun i j => intrinsicRate ω (φ i j)
      ∀ G : ℕ → Fin n → ℝ, IsAgeStructuredRenewal n ω φ G → (∀ t < ω, ∀ k, 0 < G t k) →
        let p := rvAlleleFrequency n ω f G
        ∃ T : ℕ, ∀ t, T ≤ t → ∀ k,
          |p (t + 1) k - p t k -
              p t k * (∑ j, p t j * r k j - ∑ i, ∑ j, p t i * p t j * r i j)| ≤ C * ε ^ 2

/-! ## Hamilton's local mate competition -/

/-- Hamilton's (1967) relative fitness of a diploid mutant foundress producing a proportion `r'`
of sons on a patch with `n - 1` resident foundresses producing a proportion `r` of sons: half
through daughters, `(1 - r') / (1 - r)`, and half through the share `r' / (r' + (n - 1) r)` of the
patch's `(1 - r') + (n - 1)(1 - r)` matings won by the mutant's sons, relative to the resident
value `1 - r`. -/
noncomputable def lmcFitness (n : ℕ) (r' r : ℝ) : ℝ :=
  (1 - r') / (2 * (1 - r)) +
    r' / (r' + ((n : ℝ) - 1) * r) * ((1 - r') + ((n : ℝ) - 1) * (1 - r)) / (2 * (1 - r))

/-- **Hamilton's local-mate-competition sex-ratio theorem, diploid case** (Hamilton 1967). For
`n ≥ 2` foundresses per patch, `r* = (n - 1) / (2n)` satisfies:

1. `0 < r* < 1 / 2`, and `lmcFitness n r* r* = 1`;
2. (strict uninvadability) every other proportion of sons `r' ∈ [0, 1]` has strictly lower
   fitness against residents playing `r*`;
3. (uniqueness) every resident proportion `r ∈ (0, 1)` that no `r' ∈ [0, 1]` beats equals `r*`.
-/
theorem_wanted hamilton_lmc_diploid_ess (n : ℕ) (hn : 2 ≤ n) :
    let rStar : ℝ := ((n : ℝ) - 1) / (2 * n)
    0 < rStar ∧ rStar < 1 / 2 ∧ lmcFitness n rStar rStar = 1 ∧
    (∀ r' ∈ Set.Icc (0 : ℝ) 1, r' ≠ rStar →
      lmcFitness n r' rStar < lmcFitness n rStar rStar) ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ r' ∈ Set.Icc (0 : ℝ) 1, lmcFitness n r' r ≤ lmcFitness n r r) → r = rStar

/-- Next-generation matrix of a rare sex-ratio mutant allele `m` in Hamilton's haplodiploid
local-mate-competition model with `n` foundresses per patch, resident proportion of sons `r` and
additive maternal gene action (a mother with `c` copies of `m` produces the proportion
`r + c δ / 2` of sons). The five types of mated females carrying `m` are, in order: `Wm` mated to
`W`, `Wm` mated to `m`, `mm` mated to `W`, `mm` mated to `m`, and `WW` mated to `m`. Entry
`(u, τ)` is the expected number of type-`u` mated females produced on a patch founded by one
type-`τ` foundress and `n - 1` resident `WW` foundresses mated to `W` males: sons are haploid and
carry a maternal allele, daughters carry a maternal allele and the paternal allele stored by
their mother, all offspring mate at random within the patch, and the count is divided by the
resident output `1 - r` of mated females per foundress. -/
noncomputable def haplodiploidLMCMatrix (n : ℕ) (r δ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun u τ =>
    let s : ℝ := ![r + δ / 2, r + δ / 2, r + δ, r + δ, r] τ
    let q : ℝ := ![1 / 2, 1 / 2, 1, 1, 0] τ
    let σ : ℝ := ![0, 1, 0, 1, 1] τ
    let μ : ℝ := s * q / (s + ((n : ℝ) - 1) * r)
    let d₀ : ℝ := (1 - s) * ((1 - q) * (1 - σ))
    let d₁ : ℝ := (1 - s) * (q * (1 - σ) + (1 - q) * σ)
    let d₂ : ℝ := (1 - s) * (q * σ)
    ![d₁ * (1 - μ), d₁ * μ, d₂ * (1 - μ), d₂ * μ, (d₀ + ((n : ℝ) - 1) * (1 - r)) * μ] u /
      (1 - r)

/-- **Haplodiploid local-mate-competition sex ratio** (Hamilton 1967; Taylor and Bulmer 1980).
For `n ≥ 2` foundresses per patch and a resident proportion of sons `r ∈ (0, 1)`, let
`K₀ = haplodiploidLMCMatrix n r 0`, let `K₁` be the entrywise derivative in `δ` at `δ = 0`, and
let `r* = (n - 1)(2n - 1) / (n (4n - 1))`. Then:

1. `K₀` has eigenvalue `1` with entrywise positive left and right eigenvectors `u`, `v`;
2. for all such `u` and `v`, the first-order invasion fitness `u ⬝ (K₁ v)` of a mutant that
   raises the proportion of sons is positive iff `r < r*` and vanishes iff `r = r*`, so `r*` is
   the unique singular sex ratio and it is convergence stable. -/
theorem_wanted haplodiploid_lmc_singular_sex_ratio (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr₀ : 0 < r)
    (hr₁ : r < 1) :
    let K₀ := haplodiploidLMCMatrix n r 0
    let K₁ : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun i j => deriv (fun δ => haplodiploidLMCMatrix n r δ i j) 0
    let rStar : ℝ := ((n : ℝ) - 1) * (2 * n - 1) / (n * (4 * n - 1))
    (∃ u v : Fin 5 → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      Matrix.vecMul u K₀ = u ∧ Matrix.mulVec K₀ v = v) ∧
    ∀ u v : Fin 5 → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      Matrix.vecMul u K₀ = u → Matrix.mulVec K₀ v = v →
        (0 < dotProduct u (Matrix.mulVec K₁ v) ↔ r < rStar) ∧
        (dotProduct u (Matrix.mulVec K₁ v) = 0 ↔ r = rStar)

/-! ## Kirkpatrick's two-locus sexual-selection model -/

/-- One generation of Kirkpatrick's (1982) haploid two-locus sexual-selection model. `x i j` is
the frequency among zygotes of the haplotype carrying preference allele `P_{i+1}` and trait allele
`T_{j+1}` (`i, j : Fin 2`). Males carrying `T₂` survive to mate with probability `1 - s`; `P₁`
females mate at random, while `P₂` females mate with a `T₂` male `a` times as readily as with a
`T₁` male; every female mates once with equal fecundity, and offspring are produced by haploid
meiosis with recombination fraction `r` between the loci. -/
noncomputable def kirkpatrickStep (s a r : ℝ) (x : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  let v : Fin 2 → ℝ := ![1, 1 - s]
  let pref : Fin 2 → Fin 2 → ℝ := fun i l => if i = 1 ∧ l = 1 then a else 1
  let m : Fin 2 → Fin 2 → ℝ := fun k l => x k l * v l
  let Z : Fin 2 → ℝ := fun i => ∑ k, ∑ l, m k l * pref i l
  fun p q => ∑ i, ∑ j, ∑ k, ∑ l, x i j * (m k l * pref i l / Z i) *
    ((1 - r) / 2 * ((if i = p ∧ j = q then 1 else 0) + (if k = p ∧ l = q then 1 else 0)) +
      r / 2 * ((if i = p ∧ l = q then 1 else 0) + (if k = p ∧ j = q then 1 else 0)))

/-- **Kirkpatrick's line-of-equilibria theorem** (Kirkpatrick 1982). Let `0 < s < 1`,
`a > 1 / (1 - s)` and `0 ≤ r ≤ 1 / 2`, and put `V₁ = s / ((a - 1)(1 - s))`, `V₂ = a s / (a - 1)`
and `line p₂ = ((a - 1)(1 - s) p₂ - s) / (s (a (1 - s) - 1))`. Then:

1. `0 < V₁ < V₂ < 1`;
2. every equilibrium haplotype distribution `x` of `kirkpatrickStep s a r` at which the trait
   locus is polymorphic (`0 < t₂ < 1`, where `t₂ = x 0 1 + x 1 1` and `p₂ = x 1 0 + x 1 1`)
   satisfies `V₁ < p₂ < V₂` and `t₂ = line p₂`;
3. conversely, for every `p₂ ∈ (V₁, V₂)` there is an equilibrium haplotype distribution with
   preference frequency `p₂` and trait frequency `line p₂`. -/
theorem_wanted kirkpatrick_line_of_equilibria (s a r : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : 1 / (1 - s) < a) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    let V₁ := s / ((a - 1) * (1 - s))
    let V₂ := a * s / (a - 1)
    let line : ℝ → ℝ := fun p₂ => ((a - 1) * (1 - s) * p₂ - s) / (s * (a * (1 - s) - 1))
    (0 < V₁ ∧ V₁ < V₂ ∧ V₂ < 1) ∧
    (∀ x : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ x i j) → ∑ i, ∑ j, x i j = 1 →
      0 < x 0 1 + x 1 1 → x 0 1 + x 1 1 < 1 → kirkpatrickStep s a r x = x →
        V₁ < x 1 0 + x 1 1 ∧ x 1 0 + x 1 1 < V₂ ∧ x 0 1 + x 1 1 = line (x 1 0 + x 1 1)) ∧
    ∀ p₂ : ℝ, V₁ < p₂ → p₂ < V₂ → ∃ x : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ x i j) ∧
      ∑ i, ∑ j, x i j = 1 ∧ x 1 0 + x 1 1 = p₂ ∧ x 0 1 + x 1 1 = line p₂ ∧
        kirkpatrickStep s a r x = x

/-! ## Grafen's handicap signalling theorem -/

/-- The marginal effect `w₁ = ∂w/∂a` of the signal level `a` on signaller fitness `w a p q`. -/
noncomputable def signalPartial (w : ℝ → ℝ → ℝ → ℝ) (a p q : ℝ) : ℝ :=
  deriv (fun a' => w a' p q) a

/-- The marginal effect `w₂ = ∂w/∂p` of the receiver's response `p` on signaller fitness
`w a p q`. -/
noncomputable def responsePartial (w : ℝ → ℝ → ℝ → ℝ) (a p q : ℝ) : ℝ :=
  deriv (fun p' => w a p' q) p

/-- `(A, P)` is an honest (separating) signalling equilibrium on the quality range `[q₀, q₁]`:
for every quality `q` in the range, the signal `A q` is nonnegative, the receiver's response
recovers the quality from it, `P (A q) = q`, and no signaller of quality `q` gains by deviating to
any signal `a ≥ 0`, `w a (P a) q ≤ w (A q) q q`; moreover the response to every signal `a ≥ 0`
lies in `[q₀, q₁]`. -/
def IsHonestSignallingEquilibrium (w : ℝ → ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) (A P : ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ a → P a ∈ Set.Icc q₀ q₁) ∧
    ∀ q ∈ Set.Icc q₀ q₁, 0 ≤ A q ∧ P (A q) = q ∧ ∀ a, 0 ≤ a → w a (P a) q ≤ w (A q) q q

/-- **Grafen's handicap principle: existence of honest signalling** (Grafen 1990). Let the
signaller fitness `w a p q` be continuously differentiable, strictly decreasing in the signal
(`w₁ < 0`) and strictly increasing in the response (`w₂ > 0`), satisfy the single-crossing
condition that `w₁ / w₂` is strictly increasing in the quality `q` for each fixed `a, p`, and have
bounded marginal rate `-w₂ / w₁ ≤ M`. Then for every quality range `[q₀, q₁]` with `q₀ < q₁`
there are a signal `A` and a response `P` such that `A q₀ = 0`, `A` is strictly increasing on
`[q₀, q₁]`, `A` solves the incentive-compatibility equation `A' q = -w₂ / w₁` at `(A q, q, q)`
on `[q₀, q₁]`, and `(A, P)` is an honest signalling equilibrium. -/
theorem_wanted grafen_honest_signalling_exists (w : ℝ → ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => w x.1 x.2.1 x.2.2)
    (hcost : ∀ a p q, signalPartial w a p q < 0)
    (hbenefit : ∀ a p q, 0 < responsePartial w a p q)
    (hcross : ∀ a p, StrictMono fun q => signalPartial w a p q / responsePartial w a p q)
    (hbound : ∃ M : ℝ, ∀ a p q, -(responsePartial w a p q / signalPartial w a p q) ≤ M)
    (q₀ q₁ : ℝ) (hq : q₀ < q₁) :
    ∃ A P : ℝ → ℝ, A q₀ = 0 ∧ StrictMonoOn A (Set.Icc q₀ q₁) ∧
      (∀ q ∈ Set.Icc q₀ q₁, HasDerivWithinAt A
        (-(responsePartial w (A q) q q / signalPartial w (A q) q q)) (Set.Icc q₀ q₁) q) ∧
      IsHonestSignallingEquilibrium w q₀ q₁ A P

/-- **Grafen's handicap principle: honest signals are costly** (Grafen 1990). Let the signaller
fitness `w` be continuously differentiable with `w₁ < 0` and `w₂ > 0`. If `(A, P)` is an honest
signalling equilibrium on `[q₀, q₁]` with `A` differentiable on `(q₀, q₁)`, then:

1. (local incentive compatibility) `w₁ (A q, q, q) A' q + w₂ (A q, q, q) = 0` on `(q₀, q₁)`;
2. `A` is strictly increasing on `[q₀, q₁]`;
3. (handicap) every quality `q ∈ (q₀, q₁]` signals at a strictly positive level, `0 < A q`, and
   pays a strict fitness cost for it, `w (A q) q q < w 0 q q`. -/
theorem_wanted grafen_honest_signals_costly (w : ℝ → ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => w x.1 x.2.1 x.2.2)
    (hcost : ∀ a p q, signalPartial w a p q < 0)
    (hbenefit : ∀ a p q, 0 < responsePartial w a p q)
    (q₀ q₁ : ℝ) (A P : ℝ → ℝ)
    (hAd : ∀ q ∈ Set.Ioo q₀ q₁, DifferentiableAt ℝ A q)
    (heq : IsHonestSignallingEquilibrium w q₀ q₁ A P) :
    (∀ q ∈ Set.Ioo q₀ q₁,
      signalPartial w (A q) q q * deriv A q + responsePartial w (A q) q q = 0) ∧
    StrictMonoOn A (Set.Icc q₀ q₁) ∧
    ∀ q ∈ Set.Ioc q₀ q₁, 0 < A q ∧ w (A q) q q < w 0 q q

/-! ## Taylor's cancellation theorem for viscous populations -/

/-- Equilibrium probability `F` of identity by descent of two distinct adults on the same patch
in the haploid infinite-island model with `N` adults per patch and offspring dispersal probability
`d`: the solution `(1 - d)² / (N - (N - 1)(1 - d)²)` of `F = (1 - d)² (1 / N + (1 - 1 / N) F)`. -/
noncomputable def viscousRelatedness (N : ℕ) (d : ℝ) : ℝ :=
  (1 - d) ^ 2 / ((N : ℝ) - ((N : ℝ) - 1) * (1 - d) ^ 2)

/-- Expected number of adult offspring of a focal adult with altruism level `x` in Taylor's
(1992) viscous island model, when its patch-mates have mean altruism level `y`, its patch has mean
altruism level `z` and the population has mean altruism level `x₀`. Fecundity is `1 - c x + b y`
(cost `c` to the actor, benefit `b` from patch-mates), a fraction `1 - d` of offspring stays and
competes for the patch's breeding sites with the `(1 - d)` patch output `1 + (b - c) z` and the
immigrant output `d (1 + (b - c) x₀)`, and dispersed offspring compete against the population
mean output `1 + (b - c) x₀`. -/
noncomputable def viscousFitness (b c d x₀ x y z : ℝ) : ℝ :=
  (1 - d) * (1 - c * x + b * y) / ((1 - d) * (1 + (b - c) * z) + d * (1 + (b - c) * x₀)) +
    d * (1 - c * x + b * y) / (1 + (b - c) * x₀)

/-- **Taylor's cancellation theorem** (Taylor 1992; direct-fitness form of Taylor and Frank
1996). Let `N ≥ 1` adults live on each patch, let `b, c` be the benefit and cost of altruism and
let the resident population mean fecundity `1 + (b - c) x₀` be positive. Then:

1. for every dispersal probability `d ∈ (0, 1]`, `F = viscousRelatedness N d` satisfies
   `0 ≤ F < 1` and `F = (1 - d)² (1 / N + (1 - 1 / N) F)`, and the inclusive-fitness effect
   `∂w/∂x + F ∂w/∂y + (1 / N + (1 - 1 / N) F) ∂w/∂z` of `viscousFitness` at `x = y = z = x₀`
   equals `-c (1 - F) / (1 + (b - c) x₀)`, so altruism is favoured iff `c < 0`, for every benefit
   `b` and every dispersal probability `d`;
2. relatedness strictly increases as dispersal decreases: `viscousRelatedness N` is strictly
   decreasing on `(0, 1]`. -/
theorem_wanted taylor_viscous_population_cancellation (N : ℕ) (hN : 0 < N) (b c x₀ : ℝ)
    (hf : 0 < 1 + (b - c) * x₀) :
    (∀ d ∈ Set.Ioc (0 : ℝ) 1,
      let F := viscousRelatedness N d
      0 ≤ F ∧ F < 1 ∧ F = (1 - d) ^ 2 * (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * F) ∧
        deriv (fun x => viscousFitness b c d x₀ x x₀ x₀) x₀ +
            F * deriv (fun y => viscousFitness b c d x₀ x₀ y x₀) x₀ +
            (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * F) *
              deriv (fun z => viscousFitness b c d x₀ x₀ x₀ z) x₀ =
          -(c * (1 - F)) / (1 + (b - c) * x₀)) ∧
    StrictAntiOn (viscousRelatedness N) (Set.Ioc 0 1)

/-! ## Cavalli-Sforza and Feldman's cultural transmission thresholds -/

/-- One generation of Cavalli-Sforza and Feldman's (1981) model for a dichotomous cultural trait
`H` with adult frequency `u`. Parents pair at random; the child of an `H × H`, `H × h`, `h × H`
or `h × h` pair (mother first) acquires `H` vertically with probability `b₃`, `b₂`, `b₁` or `b₀`;
with probability `f` the child instead copies a random adult of the parental generation (oblique
transmission); finally `H` carriers survive with relative viability `1 - s`. -/
noncomputable def culturalStep (b₃ b₂ b₁ b₀ f s u : ℝ) : ℝ :=
  let T := b₃ * u ^ 2 + (b₂ + b₁) * u * (1 - u) + b₀ * (1 - u) ^ 2
  let g := (1 - f) * T + f * u
  (1 - s) * g / (1 - s * g)

/-- **Cavalli-Sforza and Feldman's threshold theorem** (Cavalli-Sforza and Feldman 1981, Ch. 2).
Take faithful transmission between like parents (`b₃ = 1`, `b₀ = 0`), `b₂, b₁, f ∈ [0, 1]` and
`s < 1`, let `F = culturalStep 1 b₂ b₁ 0 f s`, and let
`ρ₀ = (1 - s)((1 - f)(b₂ + b₁) + f)` and `ρ₁ = ((1 - f)(2 - (b₂ + b₁)) + f) / (1 - s)` be the
invasion multipliers of `H` into a population of `h` and of `h` into a population of `H`, and
`u* = (ρ₀ - 1) / ((ρ₀ - 1) + (1 - s)(ρ₁ - 1))`. Then:

1. `F` maps `[0, 1]` into itself and fixes `0` and `1`;
2. (no protected polymorphism) `ρ₀` and `ρ₁` are not both greater than `1`;
3. (fixation of `H`) if `ρ₀ > 1`, every orbit started in `(0, 1]` converges to `1`; with `s > 0`
   this is fixation of a deleterious trait by cultural transmission;
4. (elimination of `H`) if `ρ₁ > 1`, every orbit started in `[0, 1)` converges to `0`;
5. (bistability) if `ρ₀ < 1` and `ρ₁ < 1`, then `u* ∈ (0, 1)` is a fixed point, orbits started in
   `[0, u*)` converge to `0` and orbits started in `(u*, 1]` converge to `1`. -/
theorem_wanted cavalli_sforza_feldman_threshold (b₂ b₁ f s : ℝ) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (hf : f ∈ Set.Icc (0 : ℝ) 1) (hs : s < 1) :
    let F := culturalStep 1 b₂ b₁ 0 f s
    let ρ₀ := (1 - s) * ((1 - f) * (b₂ + b₁) + f)
    let ρ₁ := ((1 - f) * (2 - (b₂ + b₁)) + f) / (1 - s)
    let uStar := (ρ₀ - 1) / ((ρ₀ - 1) + (1 - s) * (ρ₁ - 1))
    (∀ u ∈ Set.Icc (0 : ℝ) 1, F u ∈ Set.Icc (0 : ℝ) 1) ∧ F 0 = 0 ∧ F 1 = 1 ∧
    ¬ (1 < ρ₀ ∧ 1 < ρ₁) ∧
    (1 < ρ₀ → ∀ u ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 1)) ∧
    (1 < ρ₁ → ∀ u ∈ Set.Ico (0 : ℝ) 1, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 0)) ∧
    (ρ₀ < 1 → ρ₁ < 1 → uStar ∈ Set.Ioo (0 : ℝ) 1 ∧ F uStar = uStar ∧
      (∀ u ∈ Set.Ico 0 uStar, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 0)) ∧
      ∀ u ∈ Set.Ioc uStar 1, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 1))

/-! ## Shoval–Alon Pareto archetype theorem -/

/-- The Mahalanobis length `√(xᵀ M x)` of `x : Fin d → ℝ` for a matrix `M`. -/
noncomputable def mahalanobisNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (dotProduct x (Matrix.mulVec M x))

/-- A phenotype `v` is Pareto optimal for the task performances `P i`: no phenotype `w` performs
at least as well as `v` on every task and strictly better on some task. -/
def IsParetoOptimal {ι V : Type*} (P : ι → V → ℝ) (v : V) : Prop :=
  ¬ ∃ w, (∀ i, P i v ≤ P i w) ∧ ∃ i, P i v < P i w

/-- **Shoval–Alon Pareto archetype theorem** (Shoval et al. 2012). Let `k ≥ 1` tasks have
archetypes `arch i ∈ ℝᵈ`, let `M` be positive definite, and let the performance at task `i` be
`P i v = g i (mahalanobisNorm M (v - arch i))` with each `g i` strictly decreasing on `[0, ∞)`.
Then:

1. the Pareto-optimal phenotypes are exactly the convex hull of the archetypes;
2. every phenotype outside the hull is strictly worse on every task than some phenotype in the
   hull;
3. for every overall fitness `G (P 1 v, …, P k v)` with `G` strictly increasing (in the
   componentwise order), every global maximizer `v` lies in the hull. -/
theorem_wanted shoval_alon_pareto_archetypes (d k : ℕ) (hk : 0 < k)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosDef) (arch : Fin k → Fin d → ℝ)
    (g : Fin k → ℝ → ℝ) (hg : ∀ i, StrictAntiOn (g i) (Set.Ici 0)) :
    let P : Fin k → (Fin d → ℝ) → ℝ := fun i v => g i (mahalanobisNorm M (v - arch i))
    {v | IsParetoOptimal P v} = convexHull ℝ (Set.range arch) ∧
    (∀ v ∉ convexHull ℝ (Set.range arch),
      ∃ w ∈ convexHull ℝ (Set.range arch), ∀ i, P i v < P i w) ∧
    ∀ G : (Fin k → ℝ) → ℝ, StrictMono G →
      ∀ v, (∀ w, G (fun i => P i w) ≤ G (fun i => P i v)) → v ∈ convexHull ℝ (Set.range arch)

end WantedExt.Biology.SocialSexualCulturalEvolutionWanted
