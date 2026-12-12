/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LocalExtr

/-!
# Multilocus and fertility selection dynamics

Formal target statements for six theorems showing that selection models beyond single-locus
viability selection need not climb a fitness landscape.

Gametes of a two-locus, two-allele system are indexed by `Fin 4` in the order `AB, Ab, aB, ab`.
A fitness matrix `W : Fin 4 → Fin 4 → ℝ` gives the fitness `W i j` of the diploid formed by
gametes `i` and `j`. Marginal fitness `marginalFitness x W i = ∑ j, (W i j + W j i) / 2 * x j`
and mean fitness `w̄(x) = diploidMeanFitness x W = ∑ i, ∑ j, x i * x j * W i j` are those of
`Domains.Biology.PopulationGenetics.Selection`; for symmetric `W` the marginal fitness is
`(W x)ᵢ = ∑ j, W i j * x j`.

1. **Moran (1964):** with recombination, mean fitness can decrease in the discrete-time two-locus
   viability model, and a stable interior equilibrium need not be a local maximum of mean fitness.
2. **Akin (1979, 1982, 1983):** continuous-time selection is the Shahshahani gradient of half the
   mean fitness, but selection together with recombination has stable limit cycles.
3. **Hastings (1981):** the discrete-time two-locus viability model has attracting invariant
   closed curves containing no equilibrium (established numerically in Hastings 1981 by
   Hopf-bifurcation search).
4. **Losert and Akin (1983); Lyubich, Maistrovskii and Ol'khovskii (1980):** every trajectory of
   discrete-time single-locus multiallelic diploid viability selection converges to one
   equilibrium.
5. **Karlin and Feldman (1969, 1970):** in the symmetric two-locus viability model the symmetric
   equilibria are the roots of a cubic (at most three), there are at most seven nondegenerate
   interior equilibria, at most four of them unsymmetric, and seven is attained.
6. **Bodmer (1965); Pollak (1978); Hadeler and Liberman (1975):** multiplicative fertilities
   reduce to viability selection, while general symmetric fertilities can lower mean fertility
   and support a stable two-cycle and two simultaneously stable polymorphisms at one locus.

Sources:
- P. A. P. Moran, *On the nonexistence of adaptive topographies*, Ann. Human Genet. 27 (1964),
  383–393.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley,
  Chichester, 2000, Chapter II.
- E. Akin, *The Geometry of Population Genetics*, Lecture Notes in Biomathematics 31,
  Springer, Berlin, 1979.
- S. Shahshahani, *A new mathematical framework for the study of linkage and selection*,
  Mem. Amer. Math. Soc. 211 (1979).
- E. Akin, *Cycling in simple genetic systems*, J. Math. Biol. 13 (1982), 305–324.
- E. Akin, *Hopf bifurcation in the two locus genetic model*, Mem. Amer. Math. Soc. 44 (1983),
  no. 284.
- A. Hastings, *Stable cycling in discrete-time genetic models*, Proc. Natl. Acad. Sci. USA 78
  (1981), 7224–7225.
- V. Losert and E. Akin, *Dynamics of games and genes: discrete versus continuous time*,
  J. Math. Biol. 17 (1983), 241–251.
- Yu. I. Lyubich, G. D. Maistrovskii and Yu. G. Ol'khovskii, *Selection-induced convergence to
  equilibrium in a single-locus autosomal population*, Problems Inform. Transmission 16 (1980),
  66–75.
- L. E. Baum and J. A. Eagon, *An inequality with applications to statistical estimation for
  probabilistic functions of Markov processes and to a model for ecology*, Bull. Amer. Math.
  Soc. 73 (1967), 360–363.
- S. Karlin and M. W. Feldman, *Linkage and selection: new equilibrium properties of the
  two-locus symmetric viability model*, Proc. Natl. Acad. Sci. USA 62 (1969), 70–74.
- S. Karlin and M. W. Feldman, *Linkage and selection: two locus symmetric viability model*,
  Theoret. Population Biol. 1 (1970), 39–71.
- R. C. Lewontin and K. Kojima, *The evolutionary dynamics of complex polymorphisms*,
  Evolution 14 (1960), 458–472.
- W. F. Bodmer, *Differential fertility in population genetics models*, Genetics 51 (1965),
  411–424.
- E. Pollak, *With selection for fecundity the mean fitness does not necessarily increase*,
  Genetics 90 (1978), 383–389.
- K. P. Hadeler and U. Liberman, *Selection models with fertility differences*, J. Math. Biol. 2
  (1975), 19–32.
-/

@[expose] public section

open Filter Topology
open MathlibExt.Biology.PopulationGenetics.Selection (marginalFitness diploidMeanFitness
  diploidSelect)

namespace WantedExt.Biology.MultilocusFertilitySelectionWanted

/-! ## State spaces and stability notions -/

/-- The closed probability simplex: frequency vectors `x : Fin n → ℝ` with nonnegative entries
summing to `1`. -/
def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The interior of the probability simplex: frequency vectors `x : Fin n → ℝ` with every entry
positive and entries summing to `1`. -/
def openStdSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- `x` is a locally asymptotically stable fixed point of `f` relative to the state space `S`:
`f x = x`; (Lyapunov stability) for every `ε > 0` there is `δ > 0` such that every forward
orbit of `f` starting in `S` within distance `δ` of `x` stays within distance `ε` of `x`; and
(attraction) there is `δ > 0` such that every forward orbit starting in `S` within distance `δ`
of `x` converges to `x`. -/
def IsAsympStableFixedOn {E : Type*} [PseudoMetricSpace E] (f : E → E) (S : Set E) (x : E) :
    Prop :=
  f x = x ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ → ∀ n : ℕ, dist (f^[n] y) x < ε) ∧
    ∃ δ > 0, ∀ y ∈ S, dist y x < δ → Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x)

/-- `C` is an invariant set of `f` that is stable and attracting relative to the state space
`S`, measured by the distance `Metric.infDist y C` to `C`: `f '' C = C`; for every `ε > 0` there
is `δ > 0` such that every forward orbit starting in `S` within distance `δ` of `C` stays within
distance `ε` of `C`; and there is `δ > 0` such that the distance to `C` of every forward orbit
starting in `S` within distance `δ` of `C` tends to `0`. -/
def IsAttractingInvariantOn {E : Type*} [PseudoMetricSpace E] (f : E → E) (S C : Set E) :
    Prop :=
  f '' C = C ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, Metric.infDist y C < δ →
      ∀ n : ℕ, Metric.infDist (f^[n] y) C < ε) ∧
    ∃ δ > 0, ∀ y ∈ S, Metric.infDist y C < δ →
      Tendsto (fun n : ℕ => Metric.infDist (f^[n] y) C) atTop (𝓝 0)

/-- `u` solves the autonomous differential equation `u' = V u` at every time `t ≥ 0`. -/
def SolvesOnNonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E)
    (u : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt u (V (u t)) t

/-- The set `C` (a closed orbit) of the differential equation `u' = V u` is orbitally
asymptotically stable relative to the state space `S`: for every `ε > 0` there is `δ > 0` such
that every solution on `[0, ∞)` starting in `S` within distance `δ` of `C` stays within
distance `ε` of `C` for all `t ≥ 0`; and there is `δ > 0` such that the distance to `C` of every
solution on `[0, ∞)` starting in `S` within distance `δ` of `C` tends to `0` as `t → ∞`. -/
def IsOrbitallyAsympStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (S C : Set E) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ u : ℝ → E, u 0 ∈ S → SolvesOnNonneg V u →
      Metric.infDist (u 0) C < δ → ∀ t, 0 ≤ t → Metric.infDist (u t) C < ε) ∧
    ∃ δ > 0, ∀ u : ℝ → E, u 0 ∈ S → SolvesOnNonneg V u → Metric.infDist (u 0) C < δ →
      Tendsto (fun t => Metric.infDist (u t) C) atTop (𝓝 0)

/-- `x` is a nondegenerate fixed point of `f : (Fin n → ℝ) → Fin n → ℝ` along the simplex:
`f x = x`, and no nonzero tangent vector `v` (`∑ i, v i = 0`) is the derivative at `t = 0` of
`t ↦ f (x + t • v)`; that is, at a point where `f` is differentiable, `1` is not an eigenvalue
of the derivative of `f` on the tangent plane `∑ i, v i = 0`. -/
def IsNondegenerateFixedPoint {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  f x = x ∧ ∀ v : Fin n → ℝ, ∑ i, v i = 0 →
    HasDerivAt (fun t : ℝ => f (x + t • v)) v 0 → v = 0

/-! ## The two-locus, two-allele selection–recombination model -/

/-- The recombination sign `εᵢ` of gamete `i : Fin 4`, with gametes ordered `AB, Ab, aB, ab`:
`+1` on the coupling gametes `AB` and `ab`, `-1` on the repulsion gametes `Ab` and `aB`. -/
def gameteSign : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The linkage disequilibrium `D(x) = x_AB x_ab - x_Ab x_aB` of gamete frequencies
`x = (x_AB, x_Ab, x_aB, x_ab)`. -/
def gameteDiseq (x : Fin 4 → ℝ) : ℝ := x 0 * x 3 - x 1 * x 2

/-- One generation of the discrete-time two-locus, two-allele viability model with random union
of gametes and recombination fraction `r`:
`x'ᵢ = (xᵢ wᵢ(x) - εᵢ r W₀₃ D(x)) / w̄(x)`, with marginal fitness `wᵢ(x) = marginalFitness x W i`,
mean fitness `w̄(x) = diploidMeanFitness x W`, recombination sign `εᵢ = gameteSign i`, linkage
disequilibrium `D = gameteDiseq x`, and `W₀₃ = W 0 3` the viability of the double heterozygote
`AB/ab`. The model assumes no position effect, `W 0 3 = W 1 2` (Bürger 2000, Chapter II). -/
noncomputable def twoLocusMap (W : Fin 4 → Fin 4 → ℝ) (r : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => (x i * marginalFitness x W i - gameteSign i * r * W 0 3 * gameteDiseq x) /
    diploidMeanFitness x W

/-- The continuous-time two-locus, two-allele selection–recombination vector field with
Malthusian fitness matrix `W` and recombination rate `r`:
`ẋᵢ = xᵢ (wᵢ(x) - w̄(x)) - εᵢ r D(x)`, with `wᵢ(x) = marginalFitness x W i`,
`w̄(x) = diploidMeanFitness x W`, `εᵢ = gameteSign i` and `D = gameteDiseq x`. -/
noncomputable def twoLocusField (W : Fin 4 → Fin 4 → ℝ) (r : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  fun i => x i * (marginalFitness x W i - diploidMeanFitness x W) -
    gameteSign i * r * gameteDiseq x

/-! ## Moran's nonexistence of an adaptive topography -/

/-- **Moran's nonexistence of an adaptive topography** (Moran 1964; Bürger 2000, Chapter II).
In the discrete-time two-locus, two-allele viability model `twoLocusMap W r`, mean fitness
`w̄(x) = diploidMeanFitness x W` is not a Lyapunov function and stable equilibria need not
maximize it:

1. (Mean fitness can decrease) There are a viability matrix `W` with positive entries, symmetric
   (`W i j = W j i`) and with `W 0 3 = W 1 2`, a recombination fraction `0 < r ≤ 1 / 2`, and an
   interior gamete-frequency vector `x ∈ openStdSimplex 4` with `w̄(twoLocusMap W r x) < w̄(x)`.
2. (Equilibria in linkage disequilibrium are not critical points) For every real matrix `W`
   with `W 0 3 ≠ 0` (no symmetry is needed, since `marginalFitness` and `diploidMeanFitness`
   only see `(W i j + W j i) / 2`), every `r > 0`, and every interior fixed point
   `x ∈ openStdSimplex 4` of `twoLocusMap W r` with `gameteDiseq x ≠ 0`, the point `x` is not a
   local maximum of `w̄` on the simplex `probSimplex 4`.
3. (A stable equilibrium off the fitness peaks) There are a viability matrix `W` with positive
   entries, symmetric and with `W 0 3 = W 1 2`, a recombination fraction `0 < r ≤ 1 / 2`, and an
   interior point `x ∈ openStdSimplex 4` with `gameteDiseq x ≠ 0` that is a locally
   asymptotically stable fixed point of `twoLocusMap W r` relative to `probSimplex 4` and
   is not a local maximum of `w̄` on `probSimplex 4`. -/
theorem_wanted moran_no_adaptive_topography :
    (∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∃ x ∈ openStdSimplex 4,
        diploidMeanFitness (twoLocusMap W r x) W < diploidMeanFitness x W) ∧
    (∀ (W : Fin 4 → Fin 4 → ℝ) (r : ℝ), W 0 3 ≠ 0 → 0 < r → ∀ x ∈ openStdSimplex 4,
      twoLocusMap W r x = x → gameteDiseq x ≠ 0 →
      ¬ IsLocalMaxOn (fun y => diploidMeanFitness y W) (probSimplex 4) x) ∧
    ∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∃ x ∈ openStdSimplex 4, gameteDiseq x ≠ 0 ∧
        IsAsympStableFixedOn (twoLocusMap W r) (probSimplex 4) x ∧
        ¬ IsLocalMaxOn (fun y => diploidMeanFitness y W) (probSimplex 4) x

/-! ## Akin's selection–recombination cycling -/

/-- **Akin's selection–recombination cycling theorem** (Akin 1979, 1982, 1983).

1. (Selection is a Shahshahani gradient; Shahshahani 1979, Akin 1979) Without recombination
   (`r = 0`), for every real fitness matrix `W` (no symmetry is needed, since
   `marginalFitness` and `diploidMeanFitness` only see `(W i j + W j i) / 2`) and every interior
   point `x ∈ openStdSimplex 4`, the field `X = twoLocusField W 0` is tangent to the simplex,
   `∑ i, X x i = 0`, and for every tangent vector `v` (`∑ i, v i = 0`) the derivative of
   `s ↦ w̄(x + s • v)` at `s = 0` equals `2 * ∑ i, X x i * v i / x i`. In terms of the
   Shahshahani metric `g_x(u, v) = ∑ i, u i * v i / x i`, `X` is the Shahshahani gradient of
   `w̄ / 2`, where `w̄(y) = diploidMeanFitness y W`.
2. (Stable cycling with recombination) There are a Malthusian fitness matrix `W` with positive
   entries, symmetric and with `W 0 3 = W 1 2`, a recombination rate `r > 0`, and a solution
   `γ : ℝ → Fin 4 → ℝ` of `γ' = twoLocusField W r γ` (`HasDerivAt` at every `t`) that is
   periodic of some period `P > 0`, is not constant, stays in `openStdSimplex 4`, and whose
   orbit `Set.range γ` is orbitally asymptotically stable relative to `probSimplex 4`:
   a stable limit cycle. -/
theorem_wanted akin_selection_recombination_cycling :
    (∀ (W : Fin 4 → Fin 4 → ℝ), ∀ x ∈ openStdSimplex 4,
      ∑ i, twoLocusField W 0 x i = 0 ∧
      ∀ v : Fin 4 → ℝ, ∑ i, v i = 0 →
        HasDerivAt (fun s : ℝ => diploidMeanFitness (x + s • v) W)
          (2 * ∑ i, twoLocusField W 0 x i * v i / x i) 0) ∧
    ∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ (γ : ℝ → Fin 4 → ℝ) (P : ℝ), 0 < P ∧ Function.Periodic γ P ∧
        (∃ t, γ t ≠ γ 0) ∧ (∀ t, γ t ∈ openStdSimplex 4) ∧
        (∀ t, HasDerivAt γ (twoLocusField W r (γ t)) t) ∧
        IsOrbitallyAsympStableOn (twoLocusField W r) (probSimplex 4) (Set.range γ)

/-! ## Hastings's stable cycling in discrete time -/

/-- **Hastings's stable cycling in discrete two-locus selection** (Hastings 1981, established
numerically in the source by Hopf-bifurcation search). There are a viability matrix `W` with
positive entries, symmetric and with `W 0 3 = W 1 2`, a recombination fraction `0 < r < 1 / 2`,
and a simple closed curve `C = Set.range γ`, with `γ : ℝ → Fin 4 → ℝ` continuous, periodic of
period `1` and injective on `[0, 1)`, such that `C` lies in `openStdSimplex 4`, no point of `C` is
a fixed point of `twoLocusMap W r`, and `C` is an invariant set of `twoLocusMap W r` that is
stable and attracting relative to `probSimplex 4`. -/
theorem_wanted hastings_discrete_two_locus_stable_cycling :
    ∃ W : Fin 4 → Fin 4 → ℝ, (∀ i j, 0 < W i j) ∧ (∀ i j, W i j = W j i) ∧ W 0 3 = W 1 2 ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ ∃ γ : ℝ → Fin 4 → ℝ, Continuous γ ∧
        Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧ (∀ t, γ t ∈ openStdSimplex 4) ∧
        (∀ t, twoLocusMap W r (γ t) ≠ γ t) ∧
        IsAttractingInvariantOn (twoLocusMap W r) (probSimplex 4) (Set.range γ)

/-! ## Losert–Akin global convergence for diploid viability selection -/

/-- **Losert–Akin global convergence theorem for diploid selection** (Losert and Akin 1983;
Lyubich, Maistrovskii and Ol'khovskii 1980). Let `W : Fin n → Fin n → ℝ` have nonnegative
entries (no symmetry is needed: `marginalFitness` and `diploidMeanFitness` only see the
symmetrized matrix `(W i j + W j i) / 2`), and let `T x = diploidSelect x W` be one generation
of single-locus, `n`-allele diploid viability selection, `(T x)ᵢ = xᵢ wᵢ(x) / w̄(x)` with
`wᵢ(x) = marginalFitness x W i` and `w̄(x) = diploidMeanFitness x W`.

Simplex invariance and Baum–Eagon mean-fitness monotonicity (`w̄(x) ≤ w̄(T x)`, with equality iff
`T x = x`) are already proved in `Domains.Biology.PopulationGenetics.DiploidSelection`
(`diploidMeanFitness_le_diploidMeanFitness_diploidSelect`,
`diploidMeanFitness_diploidSelect_eq_iff`). Here we state the remaining global convergence result:
for every `x₀ ∈ probSimplex n` with `w̄(x₀) > 0` there is a fixed point `x ∈ probSimplex n` of `T`
with `T^[t] x₀ → x` as `t → ∞`. -/
theorem_wanted losert_akin_diploid_selection_convergence {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    ∀ x₀ ∈ probSimplex n, 0 < diploidMeanFitness x₀ W →
      ∃ x ∈ probSimplex n, diploidSelect x W = x ∧
        Tendsto (fun t : ℕ => (fun y => diploidSelect y W)^[t] x₀) atTop (𝓝 x)

/-! ## Karlin–Feldman symmetric two-locus viability equilibria -/

/-- The symmetric two-locus viability matrix (Lewontin and Kojima 1960; Karlin and Feldman 1970)
on gametes `AB, Ab, aB, ab`: viability `1 - δ` for `AB/AB` and `ab/ab`; `1 - α` for `Ab/Ab` and
`aB/aB`; `1 - β` for `AB/Ab` and `aB/ab` (genotypes `AABb`, `aaBb`); `1 - γ` for `AB/aB` and
`Ab/ab` (genotypes `AaBB`, `Aabb`); and `1` for both double heterozygotes `AB/ab` and `Ab/aB`. -/
def symmetricViability (α β γ δ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1 - δ, 1 - β, 1 - γ, 1],
    ![1 - β, 1 - α, 1, 1 - γ],
    ![1 - γ, 1, 1 - α, 1 - β],
    ![1, 1 - γ, 1 - β, 1 - δ]]

/-- One generation of the symmetric viability model with recombination fraction `r`:
`twoLocusMap (symmetricViability α β γ δ) r`. Its double-heterozygote viability is `1`, so the
recombination term is `εᵢ r D(x)`. -/
noncomputable def symmetricViabilityMap (α β γ δ r : ℝ) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  twoLocusMap (symmetricViability α β γ δ) r

/-- **Karlin–Feldman classification of symmetric two-locus viability equilibria** (Karlin and
Feldman 1969, 1970). Let `T = symmetricViabilityMap α β γ δ r`.

1. (Symmetric equilibria and their cubic) Let `α, β, γ, δ < 1` (all viabilities positive) and
   `r ∈ ℝ`. For every interior `x ∈ openStdSimplex 4` with `x 0 = x 3` and `x 1 = x 2`, writing
   `z = x 0 - 1 / 4`, the linkage disequilibrium is `gameteDiseq x = z`, and `T x = x` holds iff
   `2 (1 / 16 - z²) ((α - δ) / 4 + (2β + 2γ - α - δ) z) = r z`. If moreover `α = δ`, then
   `T x = x` holds iff `x 0 = 1 / 4` (the linkage-equilibrium point) or
   `4 (β + γ - δ) (1 / 16 - z²) = r`.
2. (At most three symmetric equilibria) For all real `α, β, γ, δ` and every `r > 0`, at most three
   interior points `x` with `x 0 = x 3` and `x 1 = x 2` are fixed points of `T`.
3. (At most seven nondegenerate equilibria) For `α, β, γ, δ < 1` and `0 < r ≤ 1 / 2`, at most
   seven interior points are nondegenerate fixed points of `T` (`IsNondegenerateFixedPoint`),
   and at most four of these are unsymmetric (`x 0 ≠ x 3` or `x 1 ≠ x 2`).
4. (Seven is attained) There are `α, β, γ, δ < 1` and `0 < r ≤ 1 / 2` for which `T` has exactly
   seven interior fixed points, all of them nondegenerate. -/
theorem_wanted karlin_feldman_symmetric_viability_equilibria :
    (∀ α β γ δ r : ℝ, α < 1 → β < 1 → γ < 1 → δ < 1 →
      ∀ x ∈ openStdSimplex 4, x 0 = x 3 → x 1 = x 2 →
        gameteDiseq x = x 0 - 1 / 4 ∧
        (symmetricViabilityMap α β γ δ r x = x ↔
          2 * (1 / 16 - (x 0 - 1 / 4) ^ 2) *
              ((α - δ) / 4 + (2 * β + 2 * γ - α - δ) * (x 0 - 1 / 4)) =
            r * (x 0 - 1 / 4)) ∧
        (α = δ → (symmetricViabilityMap α β γ δ r x = x ↔
          x 0 = 1 / 4 ∨ 4 * (β + γ - δ) * (1 / 16 - (x 0 - 1 / 4) ^ 2) = r))) ∧
    (∀ α β γ δ r : ℝ, 0 < r →
      {x | x ∈ openStdSimplex 4 ∧ x 0 = x 3 ∧ x 1 = x 2 ∧
        symmetricViabilityMap α β γ δ r x = x}.encard ≤ 3) ∧
    (∀ α β γ δ r : ℝ, α < 1 → β < 1 → γ < 1 → δ < 1 → 0 < r → r ≤ 1 / 2 →
      {x | x ∈ openStdSimplex 4 ∧
        IsNondegenerateFixedPoint (symmetricViabilityMap α β γ δ r) x}.encard ≤ 7 ∧
      {x | x ∈ openStdSimplex 4 ∧ ¬(x 0 = x 3 ∧ x 1 = x 2) ∧
        IsNondegenerateFixedPoint (symmetricViabilityMap α β γ δ r) x}.encard ≤ 4) ∧
    ∃ α β γ δ r : ℝ, α < 1 ∧ β < 1 ∧ γ < 1 ∧ δ < 1 ∧ 0 < r ∧ r ≤ 1 / 2 ∧
      {x | x ∈ openStdSimplex 4 ∧ symmetricViabilityMap α β γ δ r x = x}.encard = 7 ∧
      ∀ x ∈ openStdSimplex 4, symmetricViabilityMap α β γ δ r x = x →
        IsNondegenerateFixedPoint (symmetricViabilityMap α β γ δ r) x

/-! ## Fertility selection at one diallelic locus -/

/-- The probability that a parent of genotype `k : Fin 3` (`0 = AA`, `1 = Aa`, `2 = aa`)
transmits allele `A` under Mendelian segregation: `1`, `1 / 2`, `0`. -/
noncomputable def alleleTransmission : Fin 3 → ℝ := ![1, 1 / 2, 0]

/-- The Mendelian probability that a mating of genotypes `i × j` produces offspring of genotype
`k`, with `πᵢ = alleleTransmission i`: `AA` with probability `πᵢ πⱼ`, `Aa` with
`πᵢ (1 - πⱼ) + (1 - πᵢ) πⱼ`, and `aa` with `(1 - πᵢ) (1 - πⱼ)`. -/
noncomputable def offspringGenotypeProb (i j : Fin 3) : Fin 3 → ℝ :=
  ![alleleTransmission i * alleleTransmission j,
    alleleTransmission i * (1 - alleleTransmission j) +
      (1 - alleleTransmission i) * alleleTransmission j,
    (1 - alleleTransmission i) * (1 - alleleTransmission j)]

/-- One generation of discrete-time fertility selection at one diallelic locus (Bodmer 1965;
Hadeler and Liberman 1975). Adults with genotype frequencies `x = (x_AA, x_Aa, x_aa)` mate at
random, a mating of genotypes `i × j` has fertility `F i j`, and offspring follow Mendelian
segregation:
`x'ₖ = (∑ i, ∑ j, xᵢ xⱼ F i j P(i × j → k)) / F̄(x)` with
`P(i × j → k) = offspringGenotypeProb i j k` and mean fertility
`F̄(x) = diploidMeanFitness x F = ∑ i, ∑ j, xᵢ xⱼ F i j`. -/
noncomputable def fertilityMap (F : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => (∑ i, ∑ j, x i * x j * F i j * offspringGenotypeProb i j k) /
    diploidMeanFitness x F

/-- The Hardy–Weinberg genotype frequencies `(p², 2 p (1 - p), (1 - p)²)` of `AA, Aa, aa` for
allele frequency `p` of `A`. -/
def hardyWeinberg (p : ℝ) : Fin 3 → ℝ := ![p ^ 2, 2 * p * (1 - p), (1 - p) ^ 2]

/-- **Multiplicative fertility selection reduces to viability selection** (Bodmer 1965). Let
`u : Fin 3 → ℝ` be positive and let the fertility of a mating `i × j` be multiplicative,
`F i j = u i * u j`.

1. For every `x ∈ probSimplex 3`, one generation produces Hardy–Weinberg proportions,
   `fertilityMap F x = hardyWeinberg p'` with
   `p' = (x_AA u_AA + x_Aa u_Aa / 2) / ∑ i, x i * u i`.
2. From Hardy–Weinberg proportions with allele frequency `p ∈ [0, 1]` the allele frequency follows
   diploid viability selection with genotype viabilities `u`:
   `fertilityMap F (hardyWeinberg p) = hardyWeinberg p'` with
   `p' = p (p u_AA + (1 - p) u_Aa) / (p² u_AA + 2 p (1 - p) u_Aa + (1 - p)² u_aa)`.
3. For every `x ∈ probSimplex 3`, from the first generation on the mean fertility
   `F̄(y) = diploidMeanFitness y F` never decreases: `t ↦ F̄((fertilityMap F)^[t + 1] x)` is
   monotone. -/
theorem_wanted bodmer_multiplicative_fertility_reduction (u : Fin 3 → ℝ) (hu : ∀ i, 0 < u i) :
    let F : Fin 3 → Fin 3 → ℝ := fun i j => u i * u j
    (∀ x ∈ probSimplex 3,
      fertilityMap F x = hardyWeinberg ((x 0 * u 0 + x 1 * u 1 / 2) / ∑ i, x i * u i)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      fertilityMap F (hardyWeinberg p) =
        hardyWeinberg (p * (p * u 0 + (1 - p) * u 1) /
          (p ^ 2 * u 0 + 2 * p * (1 - p) * u 1 + (1 - p) ^ 2 * u 2))) ∧
    ∀ x ∈ probSimplex 3,
      Monotone (fun t : ℕ => diploidMeanFitness ((fertilityMap F)^[t + 1] x) F)

/-- **Hadeler–Liberman fertility-selection dynamics** (Pollak 1978; Hadeler and Liberman 1975).
For general symmetric fertilities at one diallelic locus, the dynamics of `fertilityMap F` is not
governed by mean fertility `F̄(x) = diploidMeanFitness x F`:

1. (Mean fertility can decrease) There are positive symmetric fertilities `F` and an allele
   frequency `0 < p < 1` such that `F̄(fertilityMap F (hardyWeinberg p)) < F̄(hardyWeinberg p)`.
2. (A stable two-cycle) There are positive symmetric fertilities `F` and a point
   `x ∈ openStdSimplex 3` with `fertilityMap F x ∈ openStdSimplex 3` and `fertilityMap F x ≠ x`
   such that `x` is a locally asymptotically stable fixed point of
   `fertilityMap F ∘ fertilityMap F` relative to `probSimplex 3`: an attracting orbit of
   period two inside the open simplex.
3. (Two stable polymorphisms) There are positive symmetric fertilities `F` and two distinct
   points `x, y ∈ openStdSimplex 3`, each a locally asymptotically stable fixed point of
   `fertilityMap F` relative to `probSimplex 3`. -/
theorem_wanted hadeler_liberman_fertility_selection_dynamics :
    (∃ F : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < F i j) ∧ (∀ i j, F i j = F j i) ∧
      ∃ p : ℝ, 0 < p ∧ p < 1 ∧
        diploidMeanFitness (fertilityMap F (hardyWeinberg p)) F <
          diploidMeanFitness (hardyWeinberg p) F) ∧
    (∃ F : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < F i j) ∧ (∀ i j, F i j = F j i) ∧
      ∃ x ∈ openStdSimplex 3, fertilityMap F x ∈ openStdSimplex 3 ∧ fertilityMap F x ≠ x ∧
        IsAsympStableFixedOn (fertilityMap F ∘ fertilityMap F) (probSimplex 3) x) ∧
    ∃ F : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < F i j) ∧ (∀ i j, F i j = F j i) ∧
      ∃ x ∈ openStdSimplex 3, ∃ y ∈ openStdSimplex 3, x ≠ y ∧
        IsAsympStableFixedOn (fertilityMap F) (probSimplex 3) x ∧
        IsAsympStableFixedOn (fertilityMap F) (probSimplex 3) y

end WantedExt.Biology.MultilocusFertilitySelectionWanted
