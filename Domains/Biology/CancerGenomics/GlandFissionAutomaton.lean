/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import MathlibExt.Probability.Distributions.ClampedLaw
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fin.VecNotation

/-!
# Gland-fission cellular automaton with Gaussian fitness changes

Sottoriva et al. (2015) model the growth of a colorectal carcinoma as a three-dimensional
cellular automaton whose units are glands. A gland of fitness `F` divides by fission; at each
division it dies instead with probability `α / F` (baseline `α = 1 / 5`), a new gland acquires a
new somatic alteration with probability `μ`, and each new alteration shifts the fitness by a
centred Gaussian increment of standard deviation `σ`, with the fitness kept in `[1, 5]`. The
simulation starts from one gland of fitness `1` at the centre of a `400 × 400 × 400` lattice and
grows the tumour to `8 * 10 ^ 6` glands; then `5` glands are sampled from each of two opposite
sides and every alteration is recorded by its pattern of presence in the sampled glands.

## Main definitions

* `Gland`, `Params`, `sourceParams`: glands (fitness and alteration labels) and the parameters.
* `clampFitness`, `deathProb`: `max 1 (min 5 x)` and `α / F`.
* `InLattice`, `lattice`, `centre`, `initial`: the lattice `[0, L)^3` of `ℤ^3`, its centre and
  the initial configuration.
* `unitSteps`, `emptyNeighbours`, `chosenNeighbour`: nearest-neighbour steps, the empty
  neighbours of a site and the neighbour selected by a draw.
* `daughter`, `step`, `config`: one gland of a fission, one update, and the configuration after
  `n` updates driven by a sequence of draws.
* `Draw`, `siteLaw`, `drawLaw`, `drawSeqLaw`: the random input of one update and its law.
* `glandCount`, `finalTumour`: the number of glands and the configuration at the first update
  where it reaches the target.
* `latticeList`, `leftSample`, `rightSample`, `presencePattern`, `samplePattern`: the side
  samples and the presence patterns of alterations.

## Lean conventions

The source fixes the lattice, the division rule, the alteration rule and the fitness rule; the
following details of the update are this module's own.

* A configuration assigns an optional gland to every site of `ℤ^3`; glands occupy sites of the
  lattice `[0, L)^3`, whose centre is `(⌊L / 2⌋, ⌊L / 2⌋, ⌊L / 2⌋)`.
* Neighbours are the six nearest neighbours of `StatMech.Lattice.hypercubicLattice 3`.
* Updates are sequential. Update `n` draws a site uniformly from the lattice. If the site is
  empty, or holds a gland with no empty neighbour in the lattice, nothing happens. Otherwise the
  gland dies when its death coin `u` satisfies `u < α / F`; else it divides: one daughter stays
  on the site and the other occupies the empty neighbour of index `k mod m` in a fixed order,
  where `m` is the number of empty neighbours and `k` is uniform on `{0, …, 59}`.
* Daughter `i` of a fission at update `n` acquires the alteration labelled `2 n + i` when its
  alteration coin is below `μ`; its fitness is then `max 1 (min 5 (F + σ Z_i))` with `Z_i`
  standard normal. Otherwise it is a copy of its parent.
* The final tumour is the configuration at the first update where the number of glands reaches
  the target; there is none when no update reaches it.
* The left and right samples are the first and the last occupied sites in the lexicographic
  order of their coordinates, the first coordinate running from left to right.

## Main results

* `fitness_mem_Icc`, `fitness_eq_one_of_fitnessSD_eq_zero`: every fitness lies in `[1, 5]`, and
  every fitness is `1` when `σ = 0`.
* `inLattice_of_config_eq_some`, `glandCount_config_succ_le`, `glandCount_finalTumour`: glands
  stay in the lattice, an update adds at most one gland, and for a positive side and a positive
  target the final tumour has exactly the target number of glands.
* `exists_parent`, `alterations_lt`: every gland after an update is a gland of the previous
  configuration or one of its daughters, and the labels at update `n` are below `2 n`.
* `drawLaw_deathCoin_lt`, `drawLaw_alterationCoin_lt`, `drawLaw_site`, `drawLaw_real_slot_mod`:
  the coins have the required probabilities, sites are uniform, and each of `m ≤ 6` empty
  neighbours is selected with probability `1 / m`.
* `drawLaw_map_newFitness`, `drawLaw_newFitness_eq_one`: the fitness after a new alteration has
  the clamped normal law, and a gland of fitness `1` keeps fitness `1` with probability `1 / 2`
  when `σ ≠ 0`.

## References

* A. Sottoriva, H. Kang, Z. Ma, T. A. Graham, M. P. Salomon, J. Zhao, P. Marjoram, K. Siegmund,
  M. F. Press, D. Shibata and C. Curtis, "A Big Bang model of human colorectal tumor growth",
  *Nature Genetics* 47 (2015), 209–216, Online Methods, "Computational framework",
  <https://doi.org/10.1038/ng.3214>, PMCID PMC4575589.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set StatMech.Lattice
open scoped unitInterval ENNReal NNReal

namespace Domains.Biology.CancerGenomics.GlandFission

/-- **Tumour gland.** A gland of the gland-fission automaton: its fitness `F`, shared by all of
its cells, and the finite set of labels of the somatic alterations it carries.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", first paragraph, doi:10.1038/ng.3214. -/
structure Gland where
  /-- The fitness `F` of the gland. -/
  fitness : ℝ
  /-- The labels of the alterations carried by the gland. -/
  alterations : Finset ℕ

/-- **Parameters of the gland-fission automaton.** The lattice side `L` (`side`), the target
number of glands (`target`), the baseline death probability `α` (`deathRate`), the probability
`μ` that a new gland acquires a new alteration (`alterationProb`), the standard deviation `σ` of
a fitness change (`fitnessSD`) and the number of glands sampled from each side (`sampleSize`).

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second and third paragraphs, doi:10.1038/ng.3214. -/
structure Params where
  /-- The number `L` of lattice points along each axis. -/
  side : ℕ
  /-- The number of glands at which the simulation stops. -/
  target : ℕ
  /-- The baseline death probability `α`. -/
  deathRate : ℝ
  /-- The probability `μ` that a new gland acquires a new alteration. -/
  alterationProb : ℝ
  /-- The standard deviation `σ` of a fitness change. -/
  fitnessSD : ℝ
  /-- The number of glands sampled from each side. -/
  sampleSize : ℕ

/-- **Source parameters of the gland-fission automaton.** Side `400`, target `8 * 10 ^ 6`
glands, baseline death probability `α = 1 / 5` and `5` glands sampled from each side, with the
alteration probability `μ` and the fitness standard deviation `s` as arguments.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second and third paragraphs, doi:10.1038/ng.3214. -/
noncomputable def sourceParams (μ s : ℝ) : Params where
  side := 400
  target := 8000000
  deathRate := 1 / 5
  alterationProb := μ
  fitnessSD := s
  sampleSize := 5

/-- **Fitness clamp.** `clampFitness x = max 1 (min 5 x)`, which lies in `[1, 5]` and equals `x`
when `x ∈ [1, 5]`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
def clampFitness (x : ℝ) : ℝ := max 1 (min 5 x)

/-- **Death probability of a dividing gland.** `deathProb p g = α / F` for a gland of fitness
`F`, with Lean's convention `α / 0 = 0`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
noncomputable def deathProb (p : Params) (g : Gland) : ℝ := p.deathRate / g.fitness

/-- **Lattice membership.** `InLattice L x` holds when every coordinate of `x` lies in `[0, L)`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def InLattice (L : ℕ) (x : Site 3) : Prop := ∀ i, 0 ≤ x i ∧ x i < L

/-- **Lattice membership is decidable.** Membership in `[0, L)^3` is decided coordinatewise.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
instance instDecidablePredInLattice (L : ℕ) : DecidablePred (InLattice L) := fun x =>
  inferInstanceAs (Decidable (∀ i, 0 ≤ x i ∧ x i < (L : ℤ)))

/-- **Simulation lattice.** The `L ^ 3` sites `[0, L)^3` of `ℤ^3`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def lattice (L : ℕ) : Finset (Site 3) := Fintype.piFinset fun _ => Finset.Ico 0 (L : ℤ)

/-- **Centre of the lattice.** The site `(⌊L / 2⌋, ⌊L / 2⌋, ⌊L / 2⌋)`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def centre (L : ℕ) : Site 3 := fun _ => ((L / 2 : ℕ) : ℤ)

/-- **Configuration of the automaton.** An optional gland at every site of `ℤ^3`; `none` marks an
empty site.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", first paragraph, doi:10.1038/ng.3214. -/
abbrev Config : Type := Site 3 → Option Gland

/-- **Initial configuration.** One gland of fitness `1` with no alterations at `centre L`, and no
other gland.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", first to third paragraphs, doi:10.1038/ng.3214. -/
def initial (L : ℕ) : Config := fun x => if x = centre L then some ⟨1, ∅⟩ else none

/-- **Nearest-neighbour steps.** The six vectors `±e₀, ±e₁, ±e₂` of `ℤ^3`, in the order
`e₀, -e₀, e₁, -e₁, e₂, -e₂`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def unitSteps : List (Site 3) :=
  [![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- **Empty neighbours of a site.** The sites `x + e`, for `e` in `unitSteps` and in that order,
that lie in `[0, L)^3` and are empty in `c`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def emptyNeighbours (L : ℕ) (c : Config) (x : Site 3) : List (Site 3) :=
  (unitSteps.map (x + ·)).filter fun y => decide (InLattice L y) && (c y).isNone

/-- **Neighbour selected by a draw.** The entry of index `k mod m` of `emptyNeighbours L c x`,
where `m` is its length; it is `x` when the list is empty.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def chosenNeighbour (L : ℕ) (c : Config) (x : Site 3) (k : Fin 60) : Site 3 :=
  (emptyNeighbours L c x).getD (k.val % (emptyNeighbours L c x).length) x

/-- **Daughter gland of a fission.** Daughter `i` of a gland `g` dividing at update `n`, with
alteration coins `w` and standard normal draws `z`: if `w i < μ` it has fitness
`clampFitness (F + σ * z i)` and the alterations of `g` together with the label `2 n + i`;
otherwise it equals `g`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", first and second paragraphs, doi:10.1038/ng.3214. -/
noncomputable def daughter (p : Params) (n : ℕ) (g : Gland) (i : Fin 2) (w : Fin 2 → I)
    (z : Fin 2 → ℝ) : Gland :=
  if (w i : ℝ) < p.alterationProb then
    ⟨clampFitness (g.fitness + p.fitnessSD * z i), insert (2 * n + (i : ℕ)) g.alterations⟩
  else g

/-- **Random input of one update.** A site, a selector `k` in `Fin 60`, a death coin `u` in
`[0, 1]`, two alteration coins in `[0, 1]` and two real noise values, in this order.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
abbrev Draw : Type := Site 3 × Fin 60 × I × (Fin 2 → I) × (Fin 2 → ℝ)

/-- **One update of the automaton.** For a draw `d = (x, k, u, w, z)`: if `x` is empty, or
`emptyNeighbours L c x` is empty, the configuration is unchanged; otherwise, for the gland `g` at
`x`, the site `x` is emptied when `u < deathProb p g`, and else `x` receives
`daughter p n g 0 w z` and `chosenNeighbour L c x k` receives `daughter p n g 1 w z`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second and third paragraphs, doi:10.1038/ng.3214. -/
noncomputable def step (p : Params) (n : ℕ) (c : Config) (d : Draw) : Config :=
  match c d.1 with
  | none => c
  | some g =>
    if emptyNeighbours p.side c d.1 = [] then c
    else if (d.2.2.1 : ℝ) < deathProb p g then Function.update c d.1 none
    else Function.update (Function.update c d.1 (some (daughter p n g 0 d.2.2.2.1 d.2.2.2.2)))
      (chosenNeighbour p.side c d.1 d.2.1) (some (daughter p n g 1 d.2.2.2.1 d.2.2.2.2))

/-- **Configuration after `n` updates.** `config p ω 0 = initial L`, and update `n` applies
`step p n` with the draw `ω n`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
noncomputable def config (p : Params) (ω : ℕ → Draw) : ℕ → Config
  | 0 => initial p.side
  | n + 1 => step p n (config p ω n) (ω n)

/-- **Number of glands.** The number of occupied sites of `[0, L)^3` in `c`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def glandCount (L : ℕ) (c : Config) : ℕ := ((lattice L).filter fun x => (c x).isSome).card

open Classical in
/-- **Tumour at the target size.** `some (config p ω N)` for the least `N` with
`target ≤ glandCount L (config p ω N)`, and `none` when there is no such `N`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
noncomputable def finalTumour (p : Params) (ω : ℕ → Draw) : Option Config :=
  if h : ∃ n, p.target ≤ glandCount p.side (config p ω n) then
    some (config p ω (Nat.find h)) else none

/-- **Lattice sites in lexicographic order.** The sites `(i, j, k)` with `i, j, k < L`, ordered
by `i`, then `j`, then `k`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def latticeList (L : ℕ) : List (Site 3) :=
  (List.range L).flatMap fun i : ℕ => (List.range L).flatMap fun j : ℕ =>
    (List.range L).map fun k : ℕ => ![(i : ℤ), (j : ℤ), (k : ℤ)]

/-- **Left-side sample.** The first `k` occupied sites of `latticeList L` (all of them when fewer
than `k` are occupied).

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def leftSample (L k : ℕ) (c : Config) : List (Site 3) :=
  ((latticeList L).filter fun x => (c x).isSome).take k

/-- **Right-side sample.** The last `k` occupied sites of `latticeList L`, listed from the last
one backwards (all of them when fewer than `k` are occupied).

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def rightSample (L k : ℕ) (c : Config) : List (Site 3) :=
  ((latticeList L).reverse.filter fun x => (c x).isSome).take k

/-- **Presence pattern of an alteration.** For a list `S` of sites, the entry for `x ∈ S` is
`true` when `x` holds a gland carrying the alteration `a` and `false` otherwise.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def presencePattern (c : Config) (S : List (Site 3)) (a : ℕ) : List Bool :=
  S.map fun x => (c x).elim false fun g => decide (a ∈ g.alterations)

/-- **Sampled presence pattern.** The presence pattern of `a` over the left-side sample followed
by the right-side sample, each of at most `sampleSize` glands.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
def samplePattern (p : Params) (c : Config) (a : ℕ) : List Bool :=
  presencePattern c (leftSample p.side p.sampleSize c ++ rightSample p.side p.sampleSize c) a

/-- **Law of the drawn site.** The uniform law on the finite set `lattice L ∪ {centre L}`, which
is nonempty for every `L`. For `L > 0` the centre lies in the lattice (`centre_mem_lattice`), and a
draw selects each lattice site with probability `1 / L ^ 3` (`drawLaw_site`).

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
noncomputable def siteLaw (L : ℕ) : Measure (Site 3) :=
  uniformOn ((insert (centre L) (lattice L) : Finset (Site 3)) : Set (Site 3))

/-- **The site law is a probability measure.** It is uniform on a finite nonempty set.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
instance isProbabilityMeasure_siteLaw (L : ℕ) : IsProbabilityMeasure (siteLaw L) :=
  isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨centre L, by simp⟩

/-- **Law of one draw.** The product of `siteLaw L`, the uniform law on `Fin 60`, the uniform law
on `[0, 1]` for the death coin, two independent uniform laws on `[0, 1]` for the alteration coins
and two independent standard normal laws.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
noncomputable def drawLaw (L : ℕ) : Measure Draw :=
  (siteLaw L).prod ((uniformOn (univ : Set (Fin 60))).prod ((volume : Measure I).prod
    ((Measure.pi fun _ : Fin 2 => (volume : Measure I)).prod
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1))))

/-- **The draw law is a probability measure.** It is a product of probability measures.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
instance isProbabilityMeasure_drawLaw (L : ℕ) : IsProbabilityMeasure (drawLaw L) := by
  unfold drawLaw
  infer_instance

/-- **Law of the draw sequence.** The draws of successive updates are independent with law
`drawLaw L`: the product measure `Measure.infinitePi fun _ => drawLaw L` on `ℕ → Draw`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
noncomputable def drawSeqLaw (L : ℕ) : Measure (ℕ → Draw) :=
  Measure.infinitePi fun _ => drawLaw L

/-! ### Basic facts -/

/-- **The clamped fitness lies in `[1, 5]`.** For every real `x`, `clampFitness x ∈ [1, 5]`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem clampFitness_mem_Icc (x : ℝ) : clampFitness x ∈ Icc (1 : ℝ) 5 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **The clamp fixes fitnesses in range.** If `x ∈ [1, 5]`, then `clampFitness x = x`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem clampFitness_of_mem {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 5) : clampFitness x = x := by
  rw [clampFitness, min_eq_right hx.2, max_eq_right hx.1]

/-- **The fitness clamp is measurable.** `clampFitness` is a measurable map `ℝ → ℝ`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem measurable_clampFitness : Measurable clampFitness :=
  Measure.measurable_max_min 1 5

/-- **The death probability is a probability.** If `0 ≤ α ≤ 1` and the gland has fitness
`F ≥ 1`, then `0 ≤ α / F ≤ 1`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem deathProb_mem_Icc {p : Params} {g : Gland} (hα0 : 0 ≤ p.deathRate)
    (hα1 : p.deathRate ≤ 1) (hF : 1 ≤ g.fitness) : deathProb p g ∈ Icc (0 : ℝ) 1 := by
  have hF0 : 0 < g.fitness := lt_of_lt_of_le one_pos hF
  refine ⟨div_nonneg hα0 hF0.le, ?_⟩
  rw [deathProb, div_le_one hF0]
  linarith

/-- **Fitter glands die less often.** If `α ≥ 0` and `0 < F ≤ F'` are the fitnesses of glands
`g` and `g'`, then `α / F' ≤ α / F`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem deathProb_anti {p : Params} {g g' : Gland} (hα : 0 ≤ p.deathRate)
    (hF : 0 < g.fitness) (hle : g.fitness ≤ g'.fitness) : deathProb p g' ≤ deathProb p g :=
  div_le_div_of_nonneg_left hα hF hle

/-- **Membership in the lattice.** `x ∈ lattice L` if and only if `InLattice L x`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem mem_lattice {L : ℕ} {x : Site 3} : x ∈ lattice L ↔ InLattice L x := by
  simp [lattice, InLattice, Fintype.mem_piFinset]

/-- **Number of lattice sites.** The lattice of side `L` has `L ^ 3` sites.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem card_lattice (L : ℕ) : (lattice L).card = L ^ 3 := by
  simp [lattice, Fintype.card_piFinset]

/-- **The centre is a lattice site.** For `L > 0`, `centre L ∈ lattice L`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem centre_mem_lattice {L : ℕ} (hL : 0 < L) : centre L ∈ lattice L := by
  rw [mem_lattice]
  intro i
  simp only [centre]
  omega

private theorem eq_vec3_iff (v : Site 3) (a b c : ℤ) :
    v = ![a, b, c] ↔ v 0 = a ∧ v 1 = b ∧ v 2 = c := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]

/-- **Unit steps are the hypercubic-lattice edges.** Two sites `x` and `y` of `ℤ^3` are adjacent
in `hypercubicLattice 3` if and only if `y - x` is one of the six `unitSteps`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem adj_iff_sub_mem_unitSteps {x y : Site 3} :
    (hypercubicLattice 3).Adj x y ↔ y - x ∈ unitSteps := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_three, unitSteps, List.mem_cons,
    List.not_mem_nil, or_false, eq_vec3_iff, Pi.sub_apply]
  omega

/-- **Empty neighbours.** `y ∈ emptyNeighbours L c x` if and only if `y` is adjacent to `x` in
`hypercubicLattice 3`, lies in `[0, L)^3` and is empty in `c`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem mem_emptyNeighbours {L : ℕ} {c : Config} {x y : Site 3} :
    y ∈ emptyNeighbours L c x ↔
      (hypercubicLattice 3).Adj x y ∧ InLattice L y ∧ c y = none := by
  simp only [emptyNeighbours, List.mem_filter, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq, Option.isNone_iff_eq_none, adj_iff_sub_mem_unitSteps]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, h1, h2⟩
    exact ⟨by simpa using he, h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨y - x, h, by abel⟩, h1, h2⟩

/-- **The selected neighbour is an empty neighbour.** If `emptyNeighbours L c x` is nonempty,
then `chosenNeighbour L c x k` belongs to it.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem chosenNeighbour_mem {L : ℕ} {c : Config} {x : Site 3} (k : Fin 60)
    (h : emptyNeighbours L c x ≠ []) : chosenNeighbour L c x k ∈ emptyNeighbours L c x := by
  have hlt : k.val % (emptyNeighbours L c x).length < (emptyNeighbours L c x).length :=
    Nat.mod_lt _ (List.length_pos_iff.2 h)
  rw [chosenNeighbour, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

/-! ### The update -/

/-- **A death removes the gland.** If `x` holds `g`, `x` has an empty neighbour and the death
coin of `d = (x, k, u, w, z)` satisfies `u < α / F`, then the update empties `x` and changes
nothing else.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem step_of_lt_deathProb {p : Params} {n : ℕ} {c : Config} {d : Draw} {g : Gland}
    (hc : c d.1 = some g) (hne : emptyNeighbours p.side c d.1 ≠ [])
    (hu : (d.2.2.1 : ℝ) < deathProb p g) : step p n c d = Function.update c d.1 none := by
  simp only [step, hc, hne, hu, ↓reduceIte]

/-- **A surviving gland splits.** If `x` holds `g`, `x` has an empty neighbour and the death coin
of `d = (x, k, u, w, z)` satisfies `α / F ≤ u`, then the update puts `daughter p n g 0 w z` at `x`
and `daughter p n g 1 w z` at `chosenNeighbour L c x k`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second and third paragraphs, doi:10.1038/ng.3214. -/
theorem step_of_deathProb_le {p : Params} {n : ℕ} {c : Config} {d : Draw} {g : Gland}
    (hc : c d.1 = some g) (hne : emptyNeighbours p.side c d.1 ≠ [])
    (hu : deathProb p g ≤ (d.2.2.1 : ℝ)) :
    step p n c d = Function.update
      (Function.update c d.1 (some (daughter p n g 0 d.2.2.2.1 d.2.2.2.2)))
      (chosenNeighbour p.side c d.1 d.2.1) (some (daughter p n g 1 d.2.2.2.1 d.2.2.2.2)) := by
  simp only [step, hc, hne, not_lt.2 hu, ↓reduceIte]

/-- **Glands after an update.** If the update gives the site `z` the gland `g`, then either `z`
held `g` before, or `g` is a daughter of a gland `g'` held at some site before.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", first and second paragraphs, doi:10.1038/ng.3214. -/
theorem step_eq_some {p : Params} {n : ℕ} {c : Config} {d : Draw} {z : Site 3} {g : Gland}
    (h : step p n c d z = some g) :
    c z = some g ∨ ∃ x g', c x = some g' ∧ ∃ i, g = daughter p n g' i d.2.2.2.1 d.2.2.2.2 := by
  unfold step at h
  rcases hc : c d.1 with _ | g0
  · simp only [hc] at h
    exact Or.inl h
  · simp only [hc] at h
    split_ifs at h with h1 h2
    · exact Or.inl h
    · by_cases hz : z = d.1
      · subst hz
        simp at h
      · rw [Function.update_of_ne hz] at h
        exact Or.inl h
    · by_cases hzy : z = chosenNeighbour p.side c d.1 d.2.1
      · subst hzy
        rw [Function.update_self] at h
        exact Or.inr ⟨d.1, g0, hc, 1, (Option.some.inj h).symm⟩
      · rw [Function.update_of_ne hzy] at h
        by_cases hzx : z = d.1
        · subst hzx
          rw [Function.update_self] at h
          exact Or.inr ⟨_, g0, hc, 0, (Option.some.inj h).symm⟩
        · rw [Function.update_of_ne hzx] at h
          exact Or.inl h

/-- **Occupied sites after an update.** If the update leaves `z` occupied, then `z` was occupied
before, or `x` has an empty neighbour and `z` is the selected neighbour
`chosenNeighbour L c x k` of the draw `d = (x, k, u, w, z')`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem step_isSome {p : Params} {n : ℕ} {c : Config} {d : Draw} {z : Site 3}
    (h : (step p n c d z).isSome) :
    (c z).isSome ∨ (emptyNeighbours p.side c d.1 ≠ [] ∧
      z = chosenNeighbour p.side c d.1 d.2.1) := by
  unfold step at h
  rcases hc : c d.1 with _ | g0
  · simp only [hc] at h
    exact Or.inl h
  · simp only [hc] at h
    split_ifs at h with h1 h2
    · exact Or.inl h
    · by_cases hz : z = d.1
      · subst hz
        simp at h
      · rw [Function.update_of_ne hz] at h
        exact Or.inl h
    · by_cases hzy : z = chosenNeighbour p.side c d.1 d.2.1
      · exact Or.inr ⟨h1, hzy⟩
      · rw [Function.update_of_ne hzy] at h
        by_cases hzx : z = d.1
        · subst hzx
          simp [hc]
        · rw [Function.update_of_ne hzx] at h
          exact Or.inl h

/-- **An update adds at most one gland.** `glandCount L (step p n c d) ≤ glandCount L c + 1`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem glandCount_step_le (p : Params) (n : ℕ) (c : Config) (d : Draw) :
    glandCount p.side (step p n c d) ≤ glandCount p.side c + 1 := by
  unfold glandCount
  calc ((lattice p.side).filter fun x => (step p n c d x).isSome).card
      ≤ (insert (chosenNeighbour p.side c d.1 d.2.1)
          ((lattice p.side).filter fun x => (c x).isSome)).card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz
        rcases step_isSome hz.2 with h | ⟨-, h⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hz.1, h⟩)
        · rw [h]
          exact Finset.mem_insert_self _ _
    _ ≤ _ := Finset.card_insert_le _ _

/-! ### Invariants of the automaton -/

private theorem daughter_fitness_mem_Icc {p : Params} {n : ℕ} {g : Gland} {i : Fin 2}
    {w : Fin 2 → I} {z : Fin 2 → ℝ} (hg : g.fitness ∈ Icc (1 : ℝ) 5) :
    (daughter p n g i w z).fitness ∈ Icc (1 : ℝ) 5 := by
  unfold daughter
  split_ifs
  exacts [clampFitness_mem_Icc _, hg]

private theorem config_zero_eq_some {p : Params} {ω : ℕ → Draw} {x : Site 3} {g : Gland}
    (h : config p ω 0 x = some g) : x = centre p.side ∧ g = ⟨1, ∅⟩ := by
  simp only [config, initial] at h
  split_ifs at h with hx
  exact ⟨hx, (Option.some.inj h).symm⟩

/-- **Fitness stays in `[1, 5]`.** Every gland of `config p ω n` has fitness in `[1, 5]`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem fitness_mem_Icc (p : Params) (ω : ℕ → Draw) (n : ℕ) {x : Site 3} {g : Gland}
    (h : config p ω n x = some g) : g.fitness ∈ Icc (1 : ℝ) 5 := by
  induction n generalizing x g with
  | zero =>
    obtain ⟨-, rfl⟩ := config_zero_eq_some h
    exact ⟨le_rfl, by norm_num⟩
  | succ n ih =>
    rcases step_eq_some h with h' | ⟨y, g', hy, i, rfl⟩
    · exact ih h'
    · exact daughter_fitness_mem_Icc (ih hy)

/-- **Neutral growth.** If `σ = 0`, every gland of `config p ω n` has fitness `1`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem fitness_eq_one_of_fitnessSD_eq_zero {p : Params} (hσ : p.fitnessSD = 0)
    (ω : ℕ → Draw) (n : ℕ) {x : Site 3} {g : Gland} (h : config p ω n x = some g) :
    g.fitness = 1 := by
  induction n generalizing x g with
  | zero =>
    obtain ⟨-, rfl⟩ := config_zero_eq_some h
    rfl
  | succ n ih =>
    rcases step_eq_some h with h' | ⟨y, g', hy, i, rfl⟩
    · exact ih h'
    · have h1 := ih hy
      unfold daughter
      split_ifs
      · simp only [hσ, zero_mul, add_zero, h1]
        exact clampFitness_of_mem ⟨le_rfl, by norm_num⟩
      · exact h1

/-- **Glands stay in the lattice.** For `L > 0`, every occupied site of `config p ω n` lies in
`[0, L)^3`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem inLattice_of_config_eq_some {p : Params} (hL : 0 < p.side) (ω : ℕ → Draw) (n : ℕ)
    {x : Site 3} {g : Gland} (h : config p ω n x = some g) : InLattice p.side x := by
  induction n generalizing x g with
  | zero =>
    obtain ⟨rfl, -⟩ := config_zero_eq_some h
    exact mem_lattice.1 (centre_mem_lattice hL)
  | succ n ih =>
    have hs : (step p n (config p ω n) (ω n) x).isSome := by
      change (config p ω (n + 1) x).isSome
      rw [h]
      rfl
    rcases step_isSome hs with h' | ⟨hne, rfl⟩
    · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h'
      exact ih hg'
    · exact (mem_emptyNeighbours.1 (chosenNeighbour_mem _ hne)).2.1

/-- **Inheritance of alterations.** Every gland `g` of `config p ω (n + 1)` comes from a gland
`g'` of `config p ω n` whose alterations it carries: either `g = g'`, or `g` is a daughter of
`g'` at update `n`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", first and second paragraphs, doi:10.1038/ng.3214. -/
theorem exists_parent (p : Params) (ω : ℕ → Draw) (n : ℕ) {x : Site 3} {g : Gland}
    (h : config p ω (n + 1) x = some g) :
    ∃ y g', config p ω n y = some g' ∧ g'.alterations ⊆ g.alterations ∧
      (g = g' ∨ ∃ i, g = daughter p n g' i (ω n).2.2.2.1 (ω n).2.2.2.2) := by
  rcases step_eq_some h with h' | ⟨y, g', hy, i, rfl⟩
  · exact ⟨x, g, h', subset_rfl, Or.inl rfl⟩
  · refine ⟨y, g', hy, ?_, Or.inr ⟨i, rfl⟩⟩
    unfold daughter
    split_ifs
    · exact Finset.subset_insert _ _
    · exact subset_rfl

/-- **Alteration labels are fresh.** Every alteration label carried by a gland of
`config p ω n` is less than `2 n`, so the labels `2 n` and `2 n + 1` of update `n` are new.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem alterations_lt (p : Params) (ω : ℕ → Draw) (n : ℕ) {x : Site 3} {g : Gland}
    (h : config p ω n x = some g) : ∀ a ∈ g.alterations, a < 2 * n := by
  induction n generalizing x g with
  | zero =>
    obtain ⟨-, rfl⟩ := config_zero_eq_some h
    simp
  | succ n ih =>
    rcases step_eq_some h with h' | ⟨y, g', hy, i, rfl⟩
    · intro a ha
      have := ih h' a ha
      omega
    · intro a ha
      unfold daughter at ha
      split_ifs at ha
      · rcases Finset.mem_insert.1 ha with rfl | ha'
        · have := i.isLt
          omega
        · have := ih hy a ha'
          omega
      · have := ih hy a ha
        omega

/-- **One initial gland.** For `L > 0`, `glandCount L (initial L) = 1`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem glandCount_initial {L : ℕ} (hL : 0 < L) : glandCount L (initial L) = 1 := by
  unfold glandCount
  have : ((lattice L).filter fun x => (initial L x).isSome) = {centre L} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [initial]
    constructor
    · rintro ⟨-, h⟩
      by_contra hx
      simp [hx] at h
    · rintro rfl
      exact ⟨centre_mem_lattice hL, by simp⟩
  rw [this, Finset.card_singleton]

/-- **At most `L ^ 3` glands.** `glandCount L c ≤ L ^ 3` for every configuration `c`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem glandCount_le (L : ℕ) (c : Config) : glandCount L c ≤ L ^ 3 :=
  (Finset.card_filter_le _ _).trans (card_lattice L).le

/-- **One update adds at most one gland.**
`glandCount L (config p ω (n + 1)) ≤ glandCount L (config p ω n) + 1`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem glandCount_config_succ_le (p : Params) (ω : ℕ → Draw) (n : ℕ) :
    glandCount p.side (config p ω (n + 1)) ≤ glandCount p.side (config p ω n) + 1 :=
  glandCount_step_le p n _ _

/-- **The final tumour has the target size.** For a positive side and a positive target, if the
final tumour is `c`, then `glandCount L c` equals the target.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem glandCount_finalTumour {p : Params} {ω : ℕ → Draw} {c : Config} (hL : 0 < p.side)
    (ht : 1 ≤ p.target) (h : finalTumour p ω = some c) : glandCount p.side c = p.target := by
  classical
  unfold finalTumour at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  refine le_antisymm ?_ (Nat.find_spec hex)
  by_cases h0 : Nat.find hex = 0
  · rw [h0]
    change glandCount p.side (initial p.side) ≤ p.target
    rw [glandCount_initial hL]
    exact ht
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero h0
    have hlt : ¬ p.target ≤ glandCount p.side (config p ω m) :=
      Nat.find_min hex (by omega)
    have hstep := glandCount_config_succ_le p ω m
    rw [hm]
    omega

/-- **No final tumour beyond the lattice.** If the target exceeds `L ^ 3`, there is no final
tumour.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem finalTumour_eq_none {p : Params} (ht : p.side ^ 3 < p.target) (ω : ℕ → Draw) :
    finalTumour p ω = none := by
  unfold finalTumour
  split_ifs with hex
  · obtain ⟨n, hn⟩ := hex
    have := glandCount_le p.side (config p ω n)
    omega
  · rfl

/-! ### Laws of the draws -/

/-- **Death coin.** For `0 ≤ t ≤ 1`, the death coin of a draw is below `t` with probability `t`.
In `step`, a gland with an empty neighbour dies exactly when its death coin is below `α / F`, so
for `0 ≤ α / F ≤ 1` it dies with probability `α / F`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_deathCoin_lt (L : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    drawLaw L {d | (d.2.2.1 : ℝ) < t} = ENNReal.ofReal t := by
  have hset : {d : Draw | (d.2.2.1 : ℝ) < t} =
      univ ×ˢ (univ ×ˢ (Iio (⟨t, ht0, ht1⟩ : I) ×ˢ univ)) := by
    ext d
    simp only [mem_prod, mem_univ, true_and, and_true, mem_Iio]
    exact Iff.rfl
  rw [hset, drawLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    unitInterval.volume_Iio]
  simp

/-- **Alteration coins.** For `0 ≤ t ≤ 1` and each daughter `i`, the alteration coin `i` of a
draw is below `t` with probability `t`. In `daughter`, daughter `i` acquires a new alteration
exactly when its coin is below `μ`, so for `0 ≤ μ ≤ 1` it does so with probability `μ`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_alterationCoin_lt (L : ℕ) (i : Fin 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    drawLaw L {d | (d.2.2.2.1 i : ℝ) < t} = ENNReal.ofReal t := by
  have hset : {d : Draw | (d.2.2.2.1 i : ℝ) < t} =
      univ ×ˢ (univ ×ˢ (univ ×ˢ
        ((Function.eval i ⁻¹' Iio (⟨t, ht0, ht1⟩ : I)) ×ˢ univ))) := by
    ext d
    simp only [mem_prod, mem_univ, true_and, and_true, mem_preimage, Function.eval, mem_Iio]
    exact Iff.rfl
  rw [hset, drawLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod,
    (measurePreserving_eval (fun _ : Fin 2 => (volume : Measure I)) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet, unitInterval.volume_Iio]
  simp

/-- **Uniform site.** For `L > 0`, a draw selects each lattice site with probability
`1 / L ^ 3`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_site {L : ℕ} (hL : 0 < L) {x : Site 3} (hx : x ∈ lattice L) :
    drawLaw L {d | d.1 = x} = 1 / (L : ℝ≥0∞) ^ 3 := by
  have hset : {d : Draw | d.1 = x} = (({x} : Finset (Site 3)) : Set (Site 3)) ×ˢ univ := by
    ext d
    simp
  rw [hset, drawLaw, Measure.prod_prod, measure_univ, mul_one, siteLaw,
    Finset.insert_eq_of_mem (centre_mem_lattice hL), uniformOn_apply_finset,
    Finset.inter_singleton_of_mem hx, Finset.card_singleton, card_lattice]
  push_cast
  rfl

/-- **Uniform choice of the empty neighbour.** For `1 ≤ m ≤ 6` and `j < m`, the selector `k` of
a draw satisfies `k mod m = j` with probability `1 / m`, so each of `m` empty neighbours is
selected with probability `1 / m`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_real_slot_mod (L : ℕ) {m j : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (hj : j < m) :
    (drawLaw L).real {d | d.2.1.val % m = j} = 1 / m := by
  set F : Finset (Fin 60) := Finset.univ.filter fun k : Fin 60 => k.val % m = j with hF
  have hset : {d : Draw | d.2.1.val % m = j} = univ ×ˢ ((F : Set (Fin 60)) ×ˢ univ) := by
    ext d
    simp [hF]
  have hcard : F.card * m = 60 := by
    rw [hF]
    interval_cases m <;> interval_cases j <;> decide
  rw [measureReal_def, hset, drawLaw, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, one_mul, mul_one, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hc : (F.card : ℝ) * m = 60 := by exact_mod_cast hcard
  field_simp
  push_cast
  linarith

/-- **Normal noise.** The noise value `i` of a draw has the standard normal law.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_map_noise (L : ℕ) (i : Fin 2) :
    (drawLaw L).map (fun d => d.2.2.2.2 i) = gaussianReal 0 1 := by
  unfold drawLaw
  exact ((measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp
      (measurePreserving_snd.comp measurePreserving_snd)))).map_eq

/-- **Law of the fitness after a new alteration.** For reals `F` and `s` and each daughter `i`,
the value `clampFitness (F + s Z_i)`, where `Z_i` is the noise value `i` of a draw, has the image
under `clampFitness` of the normal law `N(F, s²)`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_map_newFitness (L : ℕ) (i : Fin 2) (F s : ℝ) :
    (drawLaw L).map (fun d => clampFitness (F + s * d.2.2.2.2 i)) =
      (gaussianReal F ⟨s ^ 2, sq_nonneg s⟩).map clampFitness := by
  have hnoise : Measurable fun d : Draw => d.2.2.2.2 i := by fun_prop
  have haff : Measurable fun z : ℝ => F + s * z := by fun_prop
  have hgauss : (gaussianReal 0 1).map (fun z : ℝ => F + s * z) =
      gaussianReal F ⟨s ^ 2, sq_nonneg s⟩ := by
    have hcomp : (fun z : ℝ => F + s * z) = (F + ·) ∘ (s * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · exact mul_one _
  calc (drawLaw L).map (fun d => clampFitness (F + s * d.2.2.2.2 i))
      = ((drawLaw L).map fun d => d.2.2.2.2 i).map (clampFitness ∘ fun z => F + s * z) :=
        (Measure.map_map (measurable_clampFitness.comp haff) hnoise).symm
    _ = ((gaussianReal 0 1).map fun z => F + s * z).map clampFitness := by
        rw [drawLaw_map_noise, Measure.map_map measurable_clampFitness haff]
    _ = _ := by rw [hgauss]

/-- **A gland at the lowest fitness.** For `s ≠ 0` and each daughter `i`, the value
`clampFitness (1 + s Z_i)`, where `Z_i` is the noise value `i` of a draw, equals `1` with
probability `1 / 2`: with `s = σ`, a mutated daughter of a gland of fitness `1` keeps fitness `1`
with probability `1 / 2`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem drawLaw_newFitness_eq_one (L : ℕ) (i : Fin 2) {s : ℝ} (hs : s ≠ 0) :
    drawLaw L {d | clampFitness (1 + s * d.2.2.2.2 i) = 1} = 1 / 2 := by
  have hmeas : Measurable fun d : Draw => clampFitness (1 + s * d.2.2.2.2 i) :=
    measurable_clampFitness.comp (by fun_prop)
  have hv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h2 : s ^ 2 = 0 := congrArg NNReal.toReal h
    exact hs (pow_eq_zero_iff two_ne_zero |>.1 h2)
  change drawLaw L ((fun d : Draw => clampFitness (1 + s * d.2.2.2.2 i)) ⁻¹' {1}) = 1 / 2
  rw [← Measure.map_apply hmeas (measurableSet_singleton 1), drawLaw_map_newFitness]
  exact gaussianReal_map_max_min_singleton_left_of_eq hv (by norm_num)

/-- **Draws of successive updates.** Under `drawSeqLaw L`, the draw of update `n` has law
`drawLaw L`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", second paragraph, doi:10.1038/ng.3214. -/
theorem drawSeqLaw_map_eval (L n : ℕ) : (drawSeqLaw L).map (fun ω => ω n) = drawLaw L :=
  Measure.infinitePi_map_eval _ n

/-! ### Samples -/

/-- **Sites of the ordered lattice list.** `x ∈ latticeList L` if and only if `InLattice L x`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem mem_latticeList {L : ℕ} {x : Site 3} : x ∈ latticeList L ↔ InLattice L x := by
  unfold latticeList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [List.mem_flatMap] at hx
    obtain ⟨j, hj, hx⟩ := hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_range] at hi hj hk
    intro t
    fin_cases t <;> simp <;> omega
  · intro h
    obtain ⟨h0, h0'⟩ := h 0
    obtain ⟨h1, h1'⟩ := h 1
    obtain ⟨h2, h2'⟩ := h 2
    refine ⟨(x 0).toNat, List.mem_range.2 (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨(x 1).toNat, List.mem_range.2 (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(x 2).toNat, List.mem_range.2 (by omega), ?_⟩
    rw [eq_comm, eq_vec3_iff]
    omega

/-- **Sampled sites are occupied.** Every site of `leftSample L k c` or `rightSample L k c` is
an occupied lattice site of `c`.

Source: A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational
framework", third paragraph, doi:10.1038/ng.3214. -/
theorem isSome_of_mem_sample {L k : ℕ} {c : Config} {x : Site 3}
    (hx : x ∈ leftSample L k c ∨ x ∈ rightSample L k c) :
    (c x).isSome ∧ InLattice L x := by
  rcases hx with hx | hx
  · have h := List.mem_of_mem_take hx
    rw [List.mem_filter] at h
    exact ⟨h.2, mem_latticeList.1 h.1⟩
  · have h := List.mem_of_mem_take hx
    rw [List.mem_filter, List.mem_reverse] at h
    exact ⟨h.2, mem_latticeList.1 h.1⟩

end Domains.Biology.CancerGenomics.GlandFission
