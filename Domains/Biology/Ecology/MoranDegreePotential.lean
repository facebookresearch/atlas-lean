/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoran
import Domains.Biology.Ecology.BdDbMoran
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The degree potential of the birth-death Moran process on a graph

Each vertex of a finite simple graph `G` on `n` vertices holds a mutant, of fitness `r`, or a
resident, of fitness `1`. In each step of the birth-death Moran process
(`BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`) an individual is chosen to
reproduce with probability proportional to its fitness, and its offspring replaces the individual
at a uniformly random neighbour. The potential of a mutant set `S` is
`φ(S) = ∑_{v ∈ S} 1 / deg v` (`potential G S`), and the drift between disjoint vertex sets `A` and
`B` is `Dr(A, B) = ∑ 1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ A`,
`y ∈ B` (`drift G A B`). On a nonempty vertex set with `r > 0`, the expected change of `φ` in one
step from `S` is `(r - 1) / W(S) · Dr(S, V \ S)`, where `W(S) = n + (r - 1) |S|` is the total
fitness; it has the sign of `r - 1`. Comparing `φ(S) / φ(V)` with the fixation probability
`ρ(S) = BirthDeathMoran.fixationProbFrom G (fun _ => r) (fun _ => 1) S` on a connected graph with
at least two vertices gives the neutral fixation probability and bounds on either side of it.

## Main results

* `sum_transitionMatrix_mul_potential`: **the expected change of the potential**. On a nonempty
  vertex set, for `r > 0`, the expected change of `φ` in one step from `S` is
  `(r - 1) / (n + (r - 1) |S|) · Dr(S, V \ S)`.
* `sub_one_div_mul_drift_le`: **Lemma 8 of Goldberg, Lapinskas and Richerby**. On a nonempty
  vertex set, for `r ≥ 1`, the expected change of `φ` in one step from `S` is at least
  `(r - 1) / (r n) · Dr(S, V \ S)`.
* `fixationProb_one`: **the neutral fixation probability**. On a connected graph with `n`
  vertices, a single mutant of fitness `1` placed at a uniformly random vertex fixes with
  probability `1 / n`.
* `inv_card_le_fixationProb` and `fixationProb_le_inv_card`: on a connected graph with `n`
  vertices, a single mutant of fitness `r` placed at a uniformly random vertex fixes with
  probability at least `1 / n` if `r ≥ 1`, and at most `1 / n` if `0 < r ≤ 1`.

## Implementation notes

`potential`, `drift` and `extinctionProbFrom` are undocumented parts of the model. A vertex with
no neighbour has potential `0`, by Lean's convention `1 / 0 = 0`; on a connected graph this
happens only on the graph with one vertex, where the single mutant has fixed already.

The expected change of a function of the mutant set is the sum of
`BirthDeathMoran.sum_mul_sub_eq_sum_cut` over the edges that leave `S`, divided by the total
fitness (`sum_transitionMatrix_mul_sub`); for `φ` the two moves across an edge `{x, y}` with
`x ∈ S` contribute `r / (deg x · deg y)` and `-1 / (deg x · deg y)`. For `r = 1` the function
`S ↦ φ(S) / φ(V)` therefore solves the first-step equations, and on a connected graph with at
least two vertices it takes the values `0` at `∅` and `1` at `V`, so
`BirthDeathMoran.fixationProbFrom_eq_of_harmonic` identifies it with the fixation probability
(`fixationProbFrom_one`). For `r ≥ 1` it is a subsolution and for `0 < r ≤ 1` a supersolution, and
the maximum principle `Matrix.nonpos_of_subharmonic` compares it with `ρ`
(`le_fixationProbFrom_of_subharmonic`, `fixationProbFrom_le_of_superharmonic`); its hypothesis,
that every state other than `∅` and `V` reaches one of them, holds on a connected graph with
positive fitness values, as every nonempty state reaches `V` (`exists_pow_pos_univ`, from
`BdDbMoran.exists_pow_pos_univ`).

`extinctionProbFrom G a b S` is the limit of the entry `Pⁿ(S, ∅)` of the powers of the transition
matrix `P`. On a nonempty vertex set with positive fitness values, `∅` is absorbing, so `Pⁿ(S, ∅)`
is the probability that the mutants started from `S` have died out within `n` steps, and it
increases to `extinctionProbFrom G a b S` (`tendsto_extinctionProbFrom`); on a connected graph
the mutants fix or die out with probability `1` (`extinctionProbFrom_add_fixationProbFrom`, by
`Matrix.limUnder_pow_apply_eq_of_harmonic`).

Supporting public lemmas: `potential_empty`, `potential_insert`, `potential_erase`,
`sum_potential_singleton`, `drift_nonneg`, `degree_pos_of_connected`, `potential_univ_pos`,
`sum_fitness`, `sum_transitionMatrix_mul_sub`, `sum_transitionMatrix_mul_potential_one`,
`fixationProbFrom_one`, `exists_pow_pos_univ`, `le_fixationProbFrom_of_subharmonic`,
`fixationProbFrom_le_of_superharmonic`, `potential_div_le_fixationProbFrom`,
`fixationProbFrom_le_potential_div`, `tendsto_extinctionProbFrom` and
`extinctionProbFrom_add_fixationProbFrom`.

## References

* L. A. Goldberg, J. Lapinskas and D. Richerby, *Phase transitions of the Moran process and
  algorithmic consequences*, Random Structures Algorithms 56 (2020) 597–647,
  <https://doi.org/10.1002/rsa.20890>; arXiv:1804.02293v4, Sections 1.2 and 1.4, Definitions 6
  and 7 and Lemma 8.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.MoranDegreePotential

open BirthDeathMoran (transitionMatrix fixationProbFrom fixationProb fitness dispersal)
open DeathBirthMoran (replace)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The potential, the drift and the extinction probability -/

-- `φ(S) = ∑_{v ∈ S} 1 / deg v`, with Lean's convention `1 / 0 = 0` for a vertex with no
-- neighbour.
noncomputable def potential (S : Finset V) : ℝ :=
  ∑ v ∈ S, ((G.degree v : ℕ) : ℝ)⁻¹

-- `Dr(A, B) = ∑ 1 / (deg x · deg y)`, the sum over the ordered pairs `(x, y) ∈ A × B` of adjacent
-- vertices.
noncomputable def drift (A B : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (((G.degree x : ℕ) : ℝ) * (G.degree y : ℕ))⁻¹ else 0

-- The limit as `n → ∞` of the entry `Pⁿ(S, ∅)` of the `n`-th power of
-- `P = transitionMatrix G a b`, for any real fitness values (`limUnder` gives an unspecified
-- value where the limit does not exist).
noncomputable def extinctionProbFrom (a b : V → ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n => (transitionMatrix G a b ^ n) S ∅

/-! ### The potential and the drift -/

section Potential

variable {G}

omit [DecidableEq V] in
theorem potential_empty : potential G ∅ = 0 := by
  simp [potential]

-- Adding a vertex `v ∉ S` adds `1 / deg v` to the potential; removing a vertex `u ∈ S` subtracts
-- `1 / deg u`.
theorem potential_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    potential G (insert v S) = ((G.degree v : ℕ) : ℝ)⁻¹ + potential G S := by
  simp [potential, sum_insert hv]

theorem potential_erase {S : Finset V} {u : V} (hu : u ∈ S) :
    potential G (S.erase u) = potential G S - ((G.degree u : ℕ) : ℝ)⁻¹ := by
  simp [potential, sum_erase_eq_sub hu]

omit [DecidableEq V] in
theorem sum_potential_singleton : ∑ v, potential G {v} = potential G univ := by
  simp [potential]

omit [DecidableEq V] in
theorem drift_nonneg (A B : Finset V) : 0 ≤ drift G A B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> positivity

-- On a connected graph with at least two vertices every vertex has a neighbour, so the potential
-- of the whole vertex set is positive.
omit [DecidableEq V] in
theorem degree_pos_of_connected [Nontrivial V] (hG : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  exact (G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩

omit [DecidableEq V] in
theorem potential_univ_pos [Nontrivial V] (hG : G.Connected) : 0 < potential G univ :=
  sum_pos (fun v _ => by have := degree_pos_of_connected hG v; positivity) univ_nonempty

end Potential

/-! ### The expected change of the potential in one step -/

section Drift

variable {G}

-- The total fitness `W(S) = n + (r - 1) |S|` when the mutants, of fitness `r`, occupy `S` and the
-- residents have fitness `1`.
theorem sum_fitness (r : ℝ) (S : Finset V) :
    ∑ w, fitness (fun _ => r) (fun _ => (1 : ℝ)) S w = Fintype.card V + (r - 1) * #S := by
  have h (w : V) : fitness (fun _ => r) (fun _ => (1 : ℝ)) S w =
      1 + (r - 1) * (if w ∈ S then 1 else 0) := by
    unfold fitness
    split_ifs <;> ring
  simp only [h, sum_add_distrib, ← mul_sum, sum_boole]
  simp

-- On a nonempty vertex set, for positive fitness values, the expected one-step change
-- `∑_T P(S, T) g(T) - g(S)` of a function `g` of the mutant set is the sum of
-- `BirthDeathMoran.sum_mul_sub_eq_sum_cut` over the ordered pairs `(u, v)` with `u ∈ S` and
-- `v ∉ S`, divided by the total fitness.
theorem sum_transitionMatrix_mul_sub [Nonempty V] {a b : V → ℝ} (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) (S : Finset V) (g : Finset V → ℝ) :
    ∑ T, transitionMatrix G a b S T * g T - g S =
      (∑ u ∈ S, ∑ v ∈ univ \ S, (a u * dispersal G u v * (g (insert v S) - g S) +
        b v * dispersal G v u * (g (S.erase u) - g S))) / ∑ w, fitness a b S w := by
  have h1 := BirthDeathMoran.sum_selection_mul_dispersal (G := G) ha hb S
  have hgS : g S = ∑ u, ∑ v, fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v * g S := by
    simp_rw [← sum_mul, h1, one_mul]
  rw [BirthDeathMoran.sum_transitionMatrix_mul, ← BirthDeathMoran.sum_mul_sub_eq_sum_cut]
  conv_lhs => rw [hgS]
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

/-- **Expected one-step change of the degree potential in the birth-death Moran process.** Let
`G` be a finite simple graph on a nonempty vertex set `V` of `n` vertices, and let mutants have
fitness `r > 0` and residents fitness `1`. For a mutant set `S`, let `φ(S) = ∑_{v ∈ S} 1 / deg v`
(`potential G S`, with `1 / 0 = 0`), and let `Dr(S, V \ S)` (`drift G S (univ \ S)`) be the sum of
`1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ S` and `y ∉ S`. Then, for
the transition matrix `P = BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`, the
expected change of `φ` in one step from `S` is
`∑_T P(S, T) φ(T) - φ(S) = (r - 1) / (n + (r - 1) |S|) · Dr(S, V \ S)`, where
`n + (r - 1) |S|` is the total fitness.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Definitions 6 and 7 and the proof of Lemma 8, for connected graphs with at least two vertices;
the statement for every graph with a nonempty vertex set is derived here. -/
theorem sum_transitionMatrix_mul_potential [Nonempty V] {r : ℝ} (hr : 0 < r) (S : Finset V) :
    ∑ T, transitionMatrix G (fun _ => r) (fun _ => 1) S T * potential G T - potential G S =
      (r - 1) / (Fintype.card V + (r - 1) * #S) * drift G S (univ \ S) := by
  rw [sum_transitionMatrix_mul_sub (fun _ => hr) (fun _ => one_pos), sum_fitness,
    div_mul_eq_mul_div, drift, mul_sum]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ∉ S := (mem_sdiff.mp hv).2
  have huv : u ≠ v := fun h => hv' (h ▸ hu)
  rw [potential_insert hv', potential_erase hu]
  by_cases hadj : G.Adj u v
  · rw [BirthDeathMoran.dispersal_of_adj hadj, BirthDeathMoran.dispersal_of_adj hadj.symm,
      ite_eq_left hadj]
    ring
  · rw [BirthDeathMoran.dispersal_eq_zero huv hadj,
      BirthDeathMoran.dispersal_eq_zero huv.symm (fun h => hadj h.symm), ite_eq_right hadj]
    ring

/-- **Drift of the degree potential in the birth-death Moran process for `r ≥ 1`.** Let `G` be a
finite simple graph on a nonempty vertex set `V` of `n` vertices, and let mutants have fitness
`r ≥ 1` and residents fitness `1`. For a mutant set `S`, let `φ(S) = ∑_{v ∈ S} 1 / deg v`
(`potential G S`, with `1 / 0 = 0`), and let `Dr(S, V \ S)` (`drift G S (univ \ S)`) be the sum of
`1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ S` and `y ∉ S`. Then, for
the transition matrix `P = BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`, the
expected change of `φ` in one step from `S` is at least `(r - 1) / (r n)` times the drift:
`(r - 1) / (r n) · Dr(S, V \ S) ≤ ∑_T P(S, T) φ(T) - φ(S)`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Lemma 8, for `r > 1` on connected graphs with at least two vertices; the statement for `r ≥ 1` on
every graph with a nonempty vertex set is derived here. -/
theorem sub_one_div_mul_drift_le [Nonempty V] {r : ℝ} (hr : 1 ≤ r) (S : Finset V) :
    (r - 1) / (r * Fintype.card V) * drift G S (univ \ S) ≤
      ∑ T, transitionMatrix G (fun _ => r) (fun _ => 1) S T * potential G T - potential G S := by
  rw [sum_transitionMatrix_mul_potential (by linarith) S]
  refine mul_le_mul_of_nonneg_right ?_ (drift_nonneg S _)
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hS : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have hr1 : 0 ≤ r - 1 := by linarith
  have hW : 0 < (Fintype.card V : ℝ) + (r - 1) * #S := by positivity
  exact div_le_div_of_nonneg_left hr1 hW (by nlinarith)

end Drift

/-! ### Neutral fixation -/

section Neutral

variable {G}

-- On a nonempty vertex set, for `r = 1`, the potential solves the first-step equations.
theorem sum_transitionMatrix_mul_potential_one [Nonempty V] (S : Finset V) :
    ∑ T, transitionMatrix G (fun _ => 1) (fun _ => 1) S T * potential G T = potential G S := by
  have h := sum_transitionMatrix_mul_potential (G := G) one_pos S
  rwa [sub_self, zero_div, zero_mul, sub_eq_zero] at h

-- On a connected graph with at least two vertices, for `r = 1`, the mutants started from `S` fix
-- with probability `φ(S) / φ(V)`.
theorem fixationProbFrom_one [Nontrivial V] (hG : G.Connected) (S : Finset V) :
    fixationProbFrom G (fun _ => 1) (fun _ => 1) S = potential G S / potential G univ := by
  have hpos := (potential_univ_pos hG).ne'
  refine BirthDeathMoran.fixationProbFrom_eq_of_harmonic hG (fun _ => one_pos) (fun _ => one_pos)
    (φ := fun T => potential G T / potential G univ) (by simp [potential_empty]) (div_self hpos)
    (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  rw [sum_transitionMatrix_mul_potential_one]

/-- **Neutral fixation probability of the birth-death Moran process on a connected graph.** Let
`G` be a connected finite simple graph on a vertex set `V` of `n` vertices. In the birth-death
Moran process on `G` in which mutants and residents both have fitness `1`, a single mutant placed
at a uniformly random vertex fixes with probability `1 / n`:
`BirthDeathMoran.fixationProb G (fun _ => 1) (fun _ => 1) = 1 / n`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Theorem 2 (the case `r = 1`) and Section 1.4. -/
theorem fixationProb_one (hG : G.Connected) :
    fixationProb G (fun _ => 1) (fun _ => 1) = 1 / Fintype.card V := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu,
      BirthDeathMoran.fixationProbFrom_univ (fun _ => one_pos) (fun _ => one_pos)]
  · simp only [fixationProb, fixationProbFrom_one hG]
    rw [← sum_div, sum_potential_singleton, div_self (potential_univ_pos hG).ne']

end Neutral

/-! ### Comparison with sub- and supersolutions -/

section Comparison

variable {G} {a b : V → ℝ}

-- On a connected graph, for positive fitness values, every nonempty mutant set reaches `univ`
-- with positive probability.
theorem exists_pow_pos_univ (hG : G.Connected) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    {S : Finset V} (hS : S ≠ ∅) : ∃ n, 0 < (transitionMatrix G a b ^ n) S univ := by
  have : Nonempty V := hG.nonempty
  refine BdDbMoran.exists_pow_pos_univ
    (p := fun S u v => fitness a b S u / (∑ w, fitness a b S w) * dispersal G u v)
    (fun S u v => mul_nonneg (div_nonneg (BirthDeathMoran.fitness_pos ha hb S u).le
      (BirthDeathMoran.sum_fitness_pos ha hb S).le) (BirthDeathMoran.dispersal_nonneg u v))
    (fun S => BirthDeathMoran.sum_selection_mul_dispersal ha hb S) (fun T h0 h1 => ?_) hS
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr h0
  obtain ⟨z, hz⟩ : ∃ z, z ∉ T := by
    by_contra! h
    exact h1 (eq_univ_of_forall h)
  obtain ⟨u, hu, v, hv, huv⟩ := hG.preconnected.exists_adj_of_mem_of_notMem (s := (T : Set V))
    (mem_coe.mpr hw) (fun h => hz (mem_coe.mp h))
  exact ⟨u, mem_coe.mp hu, v, fun h => hv (mem_coe.mpr h),
    mul_pos (div_pos (BirthDeathMoran.fitness_pos ha hb T u)
      (BirthDeathMoran.sum_fitness_pos ha hb T)) (BirthDeathMoran.dispersal_pos_of_adj huv)⟩

-- Comparison principle: on a connected graph, with positive fitness values, a function `h` of the
-- mutant set with `h(∅) ≤ 0` and `h(V) ≤ 1` that satisfies `h(S) ≤ ∑_T P(S, T) h(T)` at every
-- state other than `∅` and `V` is at most the fixation probability.
theorem le_fixationProbFrom_of_subharmonic (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) {h : Finset V → ℝ} (h0 : h ∅ ≤ 0) (h1 : h univ ≤ 1)
    (hh : ∀ S, S ≠ ∅ → S ≠ univ → h S ≤ ∑ T, transitionMatrix G a b S T * h T)
    (S : Finset V) : h S ≤ fixationProbFrom G a b S := by
  have : Nonempty V := hG.nonempty
  have hρ := BirthDeathMoran.fixationProbFrom_eq_sum (G := G) ha hb
  suffices key : h S - fixationProbFrom G a b S ≤ 0 by linarith
  refine Matrix.nonpos_of_subharmonic
    (BirthDeathMoran.transitionMatrix_mem_rowStochastic (G := G) ha hb)
    (B := {∅, univ}) (d := fun T => h T - fixationProbFrom G a b T) (fun T hT => ?_)
    (fun T hT => ?_) (fun T hT => ?_) S
  · have hT0 : T ≠ ∅ := fun h => hT (by simp [h])
    obtain ⟨n, hn⟩ := exists_pow_pos_univ hG ha hb hT0
    exact ⟨n, univ, by simp, hn⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hT
    simp only [mul_sub, sum_sub_distrib]
    rw [← hρ T]
    linarith [hh T hT.1 hT.2]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · simp [BirthDeathMoran.fixationProbFrom_empty ha hb, h0]
    · simp [BirthDeathMoran.fixationProbFrom_univ ha hb, h1]

-- Comparison principle: on a connected graph, with positive fitness values, a function `h` of the
-- mutant set with `h(∅) ≥ 0` and `h(V) ≥ 1` that satisfies `∑_T P(S, T) h(T) ≤ h(S)` at every
-- state other than `∅` and `V` is at least the fixation probability.
theorem fixationProbFrom_le_of_superharmonic (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) {h : Finset V → ℝ} (h0 : 0 ≤ h ∅) (h1 : 1 ≤ h univ)
    (hh : ∀ S, S ≠ ∅ → S ≠ univ → ∑ T, transitionMatrix G a b S T * h T ≤ h S)
    (S : Finset V) : fixationProbFrom G a b S ≤ h S := by
  have : Nonempty V := hG.nonempty
  have hρ := BirthDeathMoran.fixationProbFrom_eq_sum (G := G) ha hb
  suffices key : fixationProbFrom G a b S - h S ≤ 0 by linarith
  refine Matrix.nonpos_of_subharmonic
    (BirthDeathMoran.transitionMatrix_mem_rowStochastic (G := G) ha hb)
    (B := {∅, univ}) (d := fun T => fixationProbFrom G a b T - h T) (fun T hT => ?_)
    (fun T hT => ?_) (fun T hT => ?_) S
  · have hT0 : T ≠ ∅ := fun h => hT (by simp [h])
    obtain ⟨n, hn⟩ := exists_pow_pos_univ hG ha hb hT0
    exact ⟨n, univ, by simp, hn⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hT
    simp only [mul_sub, sum_sub_distrib]
    rw [← hρ T]
    linarith [hh T hT.1 hT.2]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · simp [BirthDeathMoran.fixationProbFrom_empty ha hb, h0]
    · simp [BirthDeathMoran.fixationProbFrom_univ ha hb, h1]

-- On a connected graph with at least two vertices, for `r ≥ 1`, the mutants started from `S` fix
-- with probability at least `φ(S) / φ(V)`.
theorem potential_div_le_fixationProbFrom [Nontrivial V] (hG : G.Connected) {r : ℝ}
    (hr : 1 ≤ r) (S : Finset V) :
    potential G S / potential G univ ≤ fixationProbFrom G (fun _ => r) (fun _ => 1) S := by
  have hpos := potential_univ_pos hG
  refine le_fixationProbFrom_of_subharmonic hG (fun _ => by linarith) (fun _ => one_pos)
    (h := fun T => potential G T / potential G univ) (by simp [potential_empty])
    (div_self hpos.ne').le (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have h := sub_one_div_mul_drift_le (G := G) hr T
  have : 0 ≤ (r - 1) / (r * Fintype.card V) * drift G T (univ \ T) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity)) (drift_nonneg T _)
  linarith

-- On a connected graph with at least two vertices, for `0 < r ≤ 1`, the mutants started from `S`
-- fix with probability at most `φ(S) / φ(V)`.
theorem fixationProbFrom_le_potential_div [Nontrivial V] (hG : G.Connected) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1) (S : Finset V) :
    fixationProbFrom G (fun _ => r) (fun _ => 1) S ≤ potential G S / potential G univ := by
  have hpos := potential_univ_pos hG
  refine fixationProbFrom_le_of_superharmonic hG (fun _ => hr0) (fun _ => one_pos)
    (h := fun T => potential G T / potential G univ) (by simp [potential_empty])
    (div_self hpos.ne').ge (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have h := sum_transitionMatrix_mul_potential (G := G) hr0 T
  have hW : 0 < (Fintype.card V : ℝ) + (r - 1) * #T := by
    rw [← sum_fitness]
    exact BirthDeathMoran.sum_fitness_pos (fun _ => hr0) (fun _ => one_pos) T
  have : (r - 1) / (Fintype.card V + (r - 1) * #T) * drift G T (univ \ T) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)
      (drift_nonneg T _)
  linarith

/-- **Birth-death Moran fixation is at least `1 / n` for `r ≥ 1` on a connected graph.** Let `G`
be a connected finite simple graph on a vertex set `V` of `n` vertices, and let `r ≥ 1`. In the
birth-death Moran process on `G` in which mutants have fitness `r` and residents fitness `1`, a
single mutant placed at a uniformly random vertex fixes with probability at least `1 / n`:
`1 / n ≤ BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Section 1.4, for `r > 1`; the case `r = 1` is `fixationProb_one`. -/
theorem inv_card_le_fixationProb (hG : G.Connected) {r : ℝ} (hr : 1 ≤ r) :
    1 / Fintype.card V ≤ fixationProb G (fun _ => r) (fun _ => 1) := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu,
      BirthDeathMoran.fixationProbFrom_univ (fun _ => by linarith) (fun _ => one_pos)]
  · have hpos := potential_univ_pos hG
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [fixationProb]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc (1 : ℝ) = ∑ v, potential G {v} / potential G univ := by
          rw [← sum_div, sum_potential_singleton, div_self hpos.ne']
      _ ≤ ∑ v, fixationProbFrom G (fun _ => r) (fun _ => 1) {v} :=
          sum_le_sum fun v _ => potential_div_le_fixationProbFrom hG hr {v}

/-- **Birth-death Moran fixation is at most `1 / n` for `r ≤ 1` on a connected graph.** Let `G`
be a connected finite simple graph on a vertex set `V` of `n` vertices, and let `0 < r ≤ 1`. In the
birth-death Moran process on `G` in which mutants have fitness `r` and residents fitness `1`, a
single mutant placed at a uniformly random vertex fixes with probability at most `1 / n`:
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) ≤ 1 / n`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Section 1.4, for `r < 1`; the case `r = 1` is `fixationProb_one`. -/
theorem fixationProb_le_inv_card (hG : G.Connected) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    fixationProb G (fun _ => r) (fun _ => 1) ≤ 1 / Fintype.card V := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu,
      BirthDeathMoran.fixationProbFrom_univ (fun _ => hr0) (fun _ => one_pos)]
  · have hpos := potential_univ_pos hG
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [fixationProb]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc ∑ v, fixationProbFrom G (fun _ => r) (fun _ => 1) {v}
        ≤ ∑ v, potential G {v} / potential G univ :=
          sum_le_sum fun v _ => fixationProbFrom_le_potential_div hG hr0 hr {v}
      _ = 1 := by rw [← sum_div, sum_potential_singleton, div_self hpos.ne']

end Comparison

/-! ### Extinction -/

section Extinction

variable {G} {a b : V → ℝ}

-- On a nonempty vertex set, for positive fitness values, the probability `Pⁿ(S, ∅)` that the
-- mutants started from `S` have died out within `n` steps converges to `extinctionProbFrom`.
theorem tendsto_extinctionProbFrom [Nonempty V] (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset V) :
    Tendsto (fun n => (transitionMatrix G a b ^ n) S ∅) atTop
      (𝓝 (extinctionProbFrom G a b S)) :=
  Matrix.tendsto_pow_apply_of_absorbing (BirthDeathMoran.transitionMatrix_mem_rowStochastic ha hb)
    (BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb).2.1 S

-- On a connected graph, for positive fitness values, the mutants fix or die out with probability
-- `1`: the extinction and fixation probabilities from every mutant set sum to `1`.
theorem extinctionProbFrom_add_fixationProbFrom (hG : G.Connected) (ha : ∀ v, 0 < a v)
    (hb : ∀ v, 0 < b v) (S : Finset V) :
    extinctionProbFrom G a b S + fixationProbFrom G a b S = 1 := by
  have : Nonempty V := hG.nonempty
  have hspec := BirthDeathMoran.fixationProbFrom_spec (G := G) ha hb
  have hP := hspec.1
  have hρ := BirthDeathMoran.fixationProbFrom_eq_sum (G := G) ha hb
  have key := Matrix.limUnder_pow_apply_eq_of_harmonic hP (B := {∅, univ})
    (fun T hT => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl
      · exact hspec.2.1
      · exact hspec.2.2.1)
    (fun T hT => by
      have hT0 : T ≠ ∅ := fun h => hT (by simp [h])
      obtain ⟨n, hn⟩ := exists_pow_pos_univ hG ha hb hT0
      exact ⟨n, univ, by simp, hn⟩)
    (z := ∅) (by simp) (φ := fun T => 1 - fixationProbFrom G a b T)
    (fun T _ => by
      simp only [mul_sub, mul_one, sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hP T]
      rw [← hρ T])
    (by simp [BirthDeathMoran.fixationProbFrom_empty ha hb])
    (fun T hT hT0 => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl
      · exact absurd rfl hT0
      · simp [BirthDeathMoran.fixationProbFrom_univ ha hb]) S
  rw [extinctionProbFrom, key]
  ring

end Extinction

end Domains.Biology.Ecology.MoranDegreePotential
