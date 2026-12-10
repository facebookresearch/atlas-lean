/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.ArenaMemory
public import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positional determinacy of mean-payoff games

On an arena (`Cslib.Games.Arena`) with finitely many vertices and edges and a real weight on
each edge, a play has a lower mean payoff (`meanPayoffInf`), the limit inferior of the averages
of its first weights, and an upper mean payoff (`meanPayoffSup`), their limit superior. The
averages are MathlibExt's `cesaroMean` of the weight sequence, as in
`Cslib.Automata.MeanPayoff.Mode.eval`.

## Main results

* `Cslib.Games.Arena.exists_positional_optimal`: there are values and positional strategies of
  both players such that every play consistent with the strategy of `.even` has lower mean
  payoff at least the value at its start, and every play consistent with the strategy of `.odd`
  has upper mean payoff at most that value.
* `Cslib.Games.Arena.biPositionallyDetermined_meanPayoffAtLeast`: for every real threshold `x`,
  the objective "lower mean payoff at least `x`" is bi-positionally determined
  (`Cslib.Games.Arena.BiPositionallyDetermined`).
* `Cslib.Games.Arena.le_meanPayoffInf_of_closedWalk`: a play whose edges lie in a set of edges
  all of whose closed walks have average weight at least `c` has lower mean payoff at least `c`.
* `Cslib.Games.meanPayoffInf_shift` and `Cslib.Games.meanPayoffSup_shift`: dropping a finite
  prefix of a real sequence changes neither mean payoff.

## Implementation notes

* The proof goes through discounted games rather than the one-to-two-player lift of the source.
  For a discount factor `λ ∈ [0, 1)`, the discounted values are the fixed point of the operator
  that takes the best value of `w e + λ f (target e)` over the edges `e` out of a vertex, the
  largest at a vertex of `.even` and the smallest at a vertex of `.odd`; it is a
  `λ`-contraction for the distance of uniform convergence. Choosing at each vertex an edge that
  attains it gives both players optimal discounted strategies against all strategies.
* Some choice `g` attains it for infinitely many of the factors `1 - 1 / (k + 2)`. The play that
  follows `g` from a vertex is eventually periodic, so its discounted payoffs, multiplied by
  `1 - λ`, tend to the average weight of its cycle, which is the value at that vertex.
* A closed walk reachable from a vertex along plays that agree with `g` at the vertices of
  `.even` gives a lasso that agrees with `g` too, and comparing the discounted payoffs of the
  lasso and of the play that follows `g`, multiplied by `1 - λ`, shows that the closed walk has
  average weight at least the value. Removing closed walks from the prefixes of a play then
  bounds its lower mean payoff (`le_meanPayoffInf_of_closedWalk`). The argument for `.odd` is the
  same for the weights `-w`.
* Such values do not increase along an edge out of a vertex of `.even` and do not decrease along
  an edge out of a vertex of `.odd` (`Cslib.Games.Arena.value_target_le_of_owner_even` and
  `Cslib.Games.Arena.value_source_le_of_owner_odd`, undocumented).
* Plays, strategies, consistency and positionality are those of `Cslib.Games.Arena`. The value
  iteration of `Cslib.Algorithms.Lean.MarkovDecision` (`bellman_contracting`) is for a single
  maximizing agent, which does not cover the minimum at the vertices of `.odd`, and
  `Cslib.Games.MatrixMultiplication.Arena` is a game on matrices rather than on a graph.
  `Cslib.Automata.MeanPayoff.Mode.eval` takes the same limits of `cesaroMean` for the runs of
  weighted automata; its module is not imported here, as it builds on Cslib's nondeterministic
  automata and imports `CSLibExt.Computability.CookLevin`.
* The source's weights are integers; here they are real numbers, and so are the values.

## References

* A. Casares, P. Ohlmann and P. Vandenhove, "Positionality and memory", Chapter 4 of
  N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, numbering of
  arXiv:2305.10546v2, Theorem 4.4 with its partial proof for `MeanPayoff⁻`.
* N. Fijalkow and B. Monmege, "Games with payoffs", Chapter 5 of the same book: §5.2 with
  Lemma 5.1 and Corollary 5.1, and §5.3 on discounted-payoff games. The chapter's bibliographic
  notes credit positional determinacy of mean-payoff games to A. Ehrenfeucht and J. Mycielski,
  "Positional strategies for mean payoff games", *International Journal of Game Theory* 8
  (1979).
* N. Fijalkow, "Introduction", Chapter 1 of the same book: §1.9 on quantitative objectives
  and thresholds, and Definitions 1.7 and 1.10.
-/

@[expose] public section

open Filter Topology Finset
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

namespace Cslib.Games

universe u v

/-! ### Mean payoffs of real sequences -/

/-- **Lower mean payoff.** The lower mean payoff of a real sequence `ρ` is the limit inferior,
in the extended reals, of its averages `(ρ 0 + ⋯ + ρ n) / (n + 1)`.

Source: introduced here, for the objective `MeanPayoff⁻` of N. Fijalkow and B. Monmege,
"Games with payoffs", Chapter 5 of N. Fijalkow (ed.), *Games on Graphs*, numbering of
arXiv:2305.10546v2, §5.2, which is stated there as `lim inf_k (1/k) ∑_{i<k} ρ_i` for the
sequences of integer weights of the plays of an arena. -/
noncomputable def meanPayoffInf (ρ : ℕ → ℝ) : EReal :=
  liminf (fun n => ((cesaroMean ρ n : ℝ) : EReal)) atTop

/-- **Upper mean payoff.** The upper mean payoff of a real sequence `ρ` is the limit superior,
in the extended reals, of its averages `(ρ 0 + ⋯ + ρ n) / (n + 1)`.

Source: introduced here, for the objective `MeanPayoff⁺` of N. Fijalkow and B. Monmege,
"Games with payoffs", Chapter 5 of N. Fijalkow (ed.), *Games on Graphs*, numbering of
arXiv:2305.10546v2, §5.2, which is stated there as `lim sup_k (1/k) ∑_{i<k} ρ_i` for the
sequences of integer weights of the plays of an arena. -/
noncomputable def meanPayoffSup (ρ : ℕ → ℝ) : EReal :=
  limsup (fun n => ((cesaroMean ρ n : ℝ) : EReal)) atTop

theorem meanPayoffInf_le_meanPayoffSup (ρ : ℕ → ℝ) : meanPayoffInf ρ ≤ meanPayoffSup ρ :=
  liminf_le_limsup

private theorem cesaroMean_neg (ρ : ℕ → ℝ) (n : ℕ) :
    cesaroMean (fun t => -ρ t) n = -cesaroMean ρ n := by
  simp [cesaroMean, Finset.sum_neg_distrib, neg_div]

theorem meanPayoffSup_eq_neg_meanPayoffInf_neg (ρ : ℕ → ℝ) :
    meanPayoffSup ρ = -meanPayoffInf (fun t => -ρ t) := by
  have h : (fun n => ((cesaroMean (fun t => -ρ t) n : ℝ) : EReal)) =
      -(fun n => ((cesaroMean ρ n : ℝ) : EReal)) := by
    funext n
    simp [cesaroMean_neg]
  rw [meanPayoffInf, h, EReal.liminf_neg, neg_neg, meanPayoffSup]

private theorem cesaroMean_const (c : ℝ) (n : ℕ) : cesaroMean (fun _ => c) n = c := by
  have h : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [cesaroMean]
  field_simp

theorem meanPayoffInf_const (c : ℝ) : meanPayoffInf (fun _ => c) = c := by
  simp [meanPayoffInf, cesaroMean_const]

theorem meanPayoffSup_const (c : ℝ) : meanPayoffSup (fun _ => c) = c := by
  simp [meanPayoffSup, cesaroMean_const]

/-- If the partial sums of `ρ - c` are bounded below, the lower mean payoff is at least `c`. -/
private theorem le_meanPayoffInf_of_sum_sub_ge {ρ : ℕ → ℝ} {c K : ℝ}
    (h : ∀ n, -K ≤ ∑ t ∈ range n, (ρ t - c)) : (c : EReal) ≤ meanPayoffInf ρ := by
  refine EReal.ge_of_forall_gt_iff_ge.mp fun z hz => ?_
  have hz' : z < c := EReal.coe_lt_coe_iff.mp hz
  refine Filter.le_liminf_of_le (h := ?_)
  have hK : ∀ᶠ n : ℕ in atTop, K / ((n : ℝ) + 1) < c - z := by
    have ht : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat K |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp
    exact ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hK] with n hn
  refine EReal.coe_le_coe_iff.mpr ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum := h (n + 1)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hdiv : K / ((n : ℝ) + 1) * ((n : ℝ) + 1) = K := by field_simp
  rw [cesaroMean, le_div_iff₀ hpos]
  push_cast at hsum
  nlinarith

/-- If `v n = l n * u n + c n` with `l n > 0`, `l → 1` and `c → 0`, every real below the limit
inferior of `u` in the extended reals is below that of `v`. -/
private theorem lt_liminf_of_affine {u v l c : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 1))
    (hl0 : ∀ n, 0 < l n) (hc : Tendsto c atTop (𝓝 0)) (hv : ∀ n, v n = l n * u n + c n) {x : ℝ}
    (hx : (x : EReal) < liminf (fun n => (u n : EReal)) atTop) :
    (x : EReal) < liminf (fun n => (v n : EReal)) atTop := by
  obtain ⟨y, hxy, hy⟩ := EReal.lt_iff_exists_real_btwn.mp hx
  have hxy' : x < y := EReal.coe_lt_coe_iff.mp hxy
  have hu : ∀ᶠ n in atTop, (y : EReal) < u n := eventually_lt_of_lt_liminf hy
  have hlim : Tendsto (fun n => l n * y + c n) atTop (𝓝 y) := by
    simpa using (hl.mul_const y).add hc
  have hz : ∀ᶠ n in atTop, (x + y) / 2 < l n * y + c n :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have hle : (((x + y) / 2 : ℝ) : EReal) ≤ liminf (fun n => (v n : EReal)) atTop := by
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [hu, hz] with n hun hzn
    have hun' : y < u n := EReal.coe_lt_coe_iff.mp hun
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [hv n]
    nlinarith [hl0 n]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle

/-- If `v n = l n * u n + c n` with `l n > 0`, `l → 1` and `c → 0`, then `u` and `v` have the
same limit inferior in the extended reals. -/
private theorem liminf_eq_of_affine {u v l c : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 1))
    (hl0 : ∀ n, 0 < l n) (hc : Tendsto c atTop (𝓝 0)) (hv : ∀ n, v n = l n * u n + c n) :
    liminf (fun n => (u n : EReal)) atTop = liminf (fun n => (v n : EReal)) atTop := by
  have hl' : Tendsto (fun n => (l n)⁻¹) atTop (𝓝 1) := by
    simpa using hl.inv₀ one_ne_zero
  have hc' : Tendsto (fun n => -(c n / l n)) atTop (𝓝 0) := by
    simpa using (hc.div hl one_ne_zero).neg
  have hu : ∀ n, u n = (l n)⁻¹ * v n + -(c n / l n) := fun n => by
    rw [hv n]
    field_simp [(hl0 n).ne']
    ring
  refine le_antisymm ?_ ?_
  · by_contra h
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp h)
    exact absurd (lt_liminf_of_affine hl hl0 hc hv hx2) (not_lt.mpr hx1.le)
  · by_contra h
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp h)
    exact absurd (lt_liminf_of_affine hl' (fun n => inv_pos.mpr (hl0 n)) hc' hu hx2)
      (not_lt.mpr hx1.le)

/-- **Prefix independence of the lower mean payoff.** Dropping the first `k` terms of a real
sequence does not change its lower mean payoff.

Source's version: for sequences of integer weights, `MeanPayoff⁺` is prefix-independent, and by
duality so is `MeanPayoff⁻`.

Source: N. Fijalkow and B. Monmege, "Games with payoffs", Chapter 5 of N. Fijalkow (ed.),
*Games on Graphs*, numbering of arXiv:2305.10546v2, Lemma 5.1 and the remark after its
proof; the extension to real weights is derived here. -/
theorem meanPayoffInf_shift (ρ : ℕ → ℝ) (k : ℕ) :
    meanPayoffInf (fun t => ρ (t + k)) = meanPayoffInf ρ := by
  set S := ∑ t ∈ range k, ρ t with hS
  have hden : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + k + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + k + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact h1.inv_tendsto_atTop.congr fun n => by simp [one_div]
  have hc : Tendsto (fun n : ℕ => S / ((n : ℝ) + k + 1)) atTop (𝓝 0) := by
    have := hden.const_mul S
    rw [mul_zero] at this
    exact this.congr fun n => mul_one_div _ _
  have hl : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + k + 1)) atTop (𝓝 1) := by
    have hk : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + k + 1)) atTop (𝓝 0) := by
      have := hden.const_mul (k : ℝ)
      rw [mul_zero] at this
      exact this.congr fun n => mul_one_div _ _
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hk
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have h2 : (0 : ℝ) < (n : ℝ) + k + 1 := by positivity
    field_simp
    ring
  have hl0 : ∀ n : ℕ, 0 < ((n : ℝ) + 1) / ((n : ℝ) + k + 1) := fun n => by positivity
  have hv : ∀ n : ℕ, cesaroMean ρ (n + k) = ((n : ℝ) + 1) / ((n : ℝ) + k + 1) *
      cesaroMean (fun t => ρ (t + k)) n + S / ((n : ℝ) + k + 1) := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + k + 1 := by positivity
    have hsplit : ∑ t ∈ range (n + k + 1), ρ t = S + ∑ t ∈ range (n + 1), ρ (t + k) := by
      rw [show n + k + 1 = k + (n + 1) by omega, Finset.sum_range_add, hS]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by rw [add_comm]
    simp only [cesaroMean]
    rw [hsplit]
    push_cast
    field_simp
    ring
  rw [meanPayoffInf, meanPayoffInf, ← liminf_nat_add (fun n => ((cesaroMean ρ n : ℝ) : EReal)) k]
  exact liminf_eq_of_affine (u := cesaroMean fun t => ρ (t + k))
    (v := fun n => cesaroMean ρ (n + k)) hl hl0 hc hv

/-- **Prefix independence of the upper mean payoff.** Dropping the first `k` terms of a real
sequence does not change its upper mean payoff.

Source's version: for sequences of integer weights, `MeanPayoff⁺` is prefix-independent.

Source: N. Fijalkow and B. Monmege, "Games with payoffs", Chapter 5 of N. Fijalkow (ed.),
*Games on Graphs*, numbering of arXiv:2305.10546v2, Lemma 5.1; the extension to real weights is
derived here. -/
theorem meanPayoffSup_shift (ρ : ℕ → ℝ) (k : ℕ) :
    meanPayoffSup (fun t => ρ (t + k)) = meanPayoffSup ρ := by
  rw [meanPayoffSup_eq_neg_meanPayoffInf_neg, meanPayoffSup_eq_neg_meanPayoffInf_neg]
  congr 1
  exact meanPayoffInf_shift (fun t => -ρ t) k

/-! ### Plays, positional strategies and walks -/

namespace Arena

variable {A : Arena.{u, v}}

/-- The vertex of a play at step `n`, the source of its `n`-th edge. -/
private def Play.vertex (π : A.Play) (n : ℕ) : A.Vertex := A.source (π.edges n)

private theorem Play.vertex_zero (π : A.Play) : π.vertex 0 = π.start := π.first_edge

private theorem Play.target_edges (π : A.Play) (n : ℕ) : A.target (π.edges n) = π.vertex (n + 1) :=
  π.adjacent n

/-- The play whose edges are `e`, for adjacent consecutive edges. -/
private def Play.ofEdges (e : ℕ → A.Edge) (he : ∀ n, A.target (e n) = A.source (e (n + 1))) :
    A.Play where
  start := A.source (e 0)
  edges := ⟨e⟩
  first_edge := rfl
  adjacent := he

@[simp] private theorem Play.ofEdges_edges (e : ℕ → A.Edge)
    (he : ∀ n, A.target (e n) = A.source (e (n + 1))) (n : ℕ) :
    (Play.ofEdges e he).edges n = e n := rfl

@[simp] private theorem Play.ofEdges_start (e : ℕ → A.Edge)
    (he : ∀ n, A.target (e n) = A.source (e (n + 1))) :
    (Play.ofEdges e he).start = A.source (e 0) := rfl

/-- The positional strategy of player `p` that plays `pick x` at every vertex `x` of `p`. -/
private def positional (p : Player) (pick : (x : A.Vertex) → A.Move x) : A.Strategy p :=
  fun h _ => pick h.last

private theorem isPositional_positional (p : Player) (pick : (x : A.Vertex) → A.Move x) :
    IsPositional (positional p pick) := by
  intro h k _ _ hk
  change (pick h.last).val = (pick k.last).val
  rw [hk]

/-- The edge `e` agrees with the choice `pick` for player `p`: if `p` owns the source of `e`,
then `e` is the edge chosen there. -/
private def Agrees (p : Player) (pick : (x : A.Vertex) → A.Move x) (e : A.Edge) : Prop :=
  A.owner (A.source e) = p → e = (pick (A.source e)).val

private theorem consistent_positional_iff (p : Player) (pick : (x : A.Vertex) → A.Move x)
    (π : A.Play) : Consistent (positional p pick) π ↔ ∀ n, Agrees p pick (π.edges n) := by
  have hlast : ∀ n, (π.prefix n).last = A.source (π.edges n) := fun n => (π.move n).property.symm
  constructor
  · intro h n hown
    have := h n (by rw [hlast]; exact hown)
    change (pick (π.prefix n).last).val = π.edges n at this
    rw [hlast] at this
    exact this.symm
  · intro h n hown
    change (pick (π.prefix n).last).val = π.edges n
    rw [hlast] at hown ⊢
    exact (h n hown).symm

/-- A walk of length `L` inside the set of edges `S`: `L` edges of `S`, each followed by an
adjacent one. -/
private def IsWalk (S : A.Edge → Prop) (e : ℕ → A.Edge) (L : ℕ) : Prop :=
  (∀ t < L, S (e t)) ∧ ∀ t, t + 1 < L → A.target (e t) = A.source (e (t + 1))

/-- In a walk inside `S` whose closed subwalks have average weight at least `c`, the sum of the
weights exceeds `c` times the length by at most the number of vertices times a bound `B` on
`c - w`. -/
private theorem neg_le_sum_of_isWalk [Fintype A.Vertex] (S : A.Edge → Prop) (w : A.Edge → ℝ)
    (c B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ e, c - w e ≤ B)
    (hS : ∀ (e : ℕ → A.Edge) (p : ℕ), 0 < p → IsWalk S e p →
      A.target (e (p - 1)) = A.source (e 0) → c * p ≤ ∑ t ∈ range p, w (e t)) :
    ∀ (L : ℕ) (e : ℕ → A.Edge), IsWalk S e L →
      -(Fintype.card A.Vertex * B) ≤ ∑ t ∈ range L, (w (e t) - c) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro e he
  by_cases hrep : ∃ i j, i < j ∧ j < L ∧ A.source (e i) = A.source (e j)
  · obtain ⟨i, j, hij, hjL, hsrc⟩ := hrep
    -- the closed subwalk `e i, …, e (j - 1)`
    have hcyc : c * ((j - i : ℕ) : ℝ) ≤ ∑ t ∈ range (j - i), w (e (i + t)) := by
      refine hS (fun t => e (i + t)) (j - i) (by omega) ⟨fun t ht => he.1 _ (by omega),
        fun t ht => he.2 _ (by omega)⟩ ?_
      have h1 : i + (j - i - 1) + 1 = j := by omega
      have := he.2 (i + (j - i - 1)) (by omega)
      rw [h1] at this
      simpa [this] using hsrc.symm
    -- the walk with the closed subwalk removed
    set e' : ℕ → A.Edge := fun t => if t < i then e t else e (t + (j - i)) with he'
    have hwalk' : IsWalk S e' (L - (j - i)) := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · by_cases hti : t < i
        · simp only [he', hti, ↓reduceIte]; exact he.1 t (by omega)
        · simp only [he', hti, ↓reduceIte]; exact he.1 _ (by omega)
      · by_cases hti : t + 1 < i
        · have hti2 : t < i := by omega
          simp only [he', hti, hti2, ↓reduceIte]
          exact he.2 t (by omega)
        · by_cases hti' : t + 1 = i
          · have hti2 : t < i := by omega
            simp only [he', hti, hti2, ↓reduceIte]
            have := he.2 t (by omega)
            rw [this, hti', hsrc, show i + (j - i) = j by omega]
          · have hti2 : ¬ t < i := by omega
            simp only [he', hti, hti2, ↓reduceIte]
            have := he.2 (t + (j - i)) (by omega)
            rw [this, show t + (j - i) + 1 = t + 1 + (j - i) by omega]
    have hlt : L - (j - i) < L := by omega
    have hrec := ih _ hlt e' hwalk'
    have hsplit : ∑ t ∈ range L, (w (e t) - c) =
        ∑ t ∈ range (L - (j - i)), (w (e' t) - c) +
          ∑ t ∈ range (j - i), (w (e (i + t)) - c) := by
      have hL : L = i + ((j - i) + (L - j)) := by omega
      have hL' : L - (j - i) = i + (L - j) := by omega
      rw [hL', Finset.sum_range_add]
      conv_lhs => rw [hL, Finset.sum_range_add, Finset.sum_range_add]
      have h1 : ∑ t ∈ range i, (w (e' t) - c) = ∑ t ∈ range i, (w (e t) - c) :=
        Finset.sum_congr rfl fun t ht => by
          have hti : t < i := Finset.mem_range.mp ht
          simp only [he', hti, ↓reduceIte]
      have h2 : ∑ t ∈ range (L - j), (w (e' (i + t)) - c) =
          ∑ t ∈ range (L - j), (w (e (i + ((j - i) + t))) - c) :=
        Finset.sum_congr rfl fun t _ => by
          have hti : ¬ i + t < i := by omega
          simp only [he', hti, ↓reduceIte]
          congr 3
          omega
      rw [h1, h2]
      ring
    have hcyc' : 0 ≤ ∑ t ∈ range (j - i), (w (e (i + t)) - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    rw [hsplit]
    linarith
  · push Not at hrep
    have hinj : Function.Injective fun t : Fin L => A.source (e t) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hrep a b h b.2 hab
      · exact hrep b a h a.2 hab.symm
    have hcard : L ≤ Fintype.card A.Vertex := by
      simpa using Fintype.card_le_of_injective _ hinj
    have hterm : ∀ t ∈ range L, -B ≤ w (e t) - c := fun t _ => by linarith [hB (e t)]
    calc -(Fintype.card A.Vertex * B) ≤ -(L * B) := by
          have : (L : ℝ) ≤ Fintype.card A.Vertex := by exact_mod_cast hcard
          nlinarith
      _ = ∑ _t ∈ range L, -B := by simp [mul_comm]
      _ ≤ ∑ t ∈ range L, (w (e t) - c) := Finset.sum_le_sum hterm

/-- **Lower mean payoff of plays within edges whose closed walks are good.** In an arena with
finitely many vertices and edges, with real weights `w` on the edges, let `S` be a set of edges
such that every closed walk `e 0, …, e (p - 1)` of `p ≥ 1` edges of `S` (each edge followed by an
adjacent one, and the last by the first) has total weight at least `c * p`. Then every play all
of whose edges lie in `S` has lower mean payoff at least `c`.

Source's version: in a finite one-player arena with integer weights, no play from a vertex has a
larger mean payoff than the largest mean payoff of a cycle reachable from it, as the play
decomposes into a prefix and infinitely many cycles.

Source: A. Casares, P. Ohlmann and P. Vandenhove, "Positionality and memory", Chapter 4 of
N. Fijalkow (ed.), *Games on Graphs*, numbering of arXiv:2305.10546v2, partial proof of
Theorem 4.4; the extension to real weights is derived here. -/
theorem le_meanPayoffInf_of_closedWalk [Finite A.Vertex] [Finite A.Edge] (S : A.Edge → Prop)
    (w : A.Edge → ℝ) (c : ℝ)
    (hS : ∀ (e : ℕ → A.Edge) (p : ℕ), 0 < p → (∀ t < p, S (e t)) →
      (∀ t, t + 1 < p → A.target (e t) = A.source (e (t + 1))) →
      A.target (e (p - 1)) = A.source (e 0) → c * p ≤ ∑ t ∈ range p, w (e t))
    (π : A.Play) (hπ : ∀ n, S (π.edges n)) :
    (c : EReal) ≤ meanPayoffInf fun n => w (π.edges n) := by
  have := Fintype.ofFinite A.Vertex
  have := Fintype.ofFinite A.Edge
  set B : ℝ := ∑ e, |c - w e| with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun e _ => abs_nonneg _
  have hB : ∀ e, c - w e ≤ B := fun e =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |c - w e|)
      (fun e _ => abs_nonneg _) (Finset.mem_univ e))
  refine le_meanPayoffInf_of_sum_sub_ge (K := Fintype.card A.Vertex * B) fun n => ?_
  exact neg_le_sum_of_isWalk S w c B hB0 hB (fun e p hp he hcl => hS e p hp he.1 he.2 hcl) n
    (fun t => π.edges t) ⟨fun t _ => hπ t, fun t _ => π.adjacent t⟩

end Arena

/-! ### Discounted payoffs -/

/-- Along a bounded sequence `v` with `v n ≤ a n + λ v (n + 1)`, the first term is at most the
discounted sum of the bounded sequence `a`. -/
private theorem le_tsum_of_le_add {a v : ℕ → ℝ} {lam C D : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (ha : ∀ n, |a n| ≤ C) (hv : ∀ n, |v n| ≤ D) (h : ∀ n, v n ≤ a n + lam * v (n + 1)) :
    v 0 ≤ ∑' t, lam ^ t * a t := by
  have hsum : Summable fun t => lam ^ t * a t := by
    refine Summable.of_norm_bounded (g := fun t => C * lam ^ t)
      ((summable_geometric_of_lt_one h0 h1).mul_left C) fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (ha t) (pow_nonneg h0 t)
  have hpart : ∀ N, v 0 ≤ ∑ t ∈ range N, lam ^ t * a t + lam ^ N * v N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have := h N
      have hp : 0 ≤ lam ^ N := pow_nonneg h0 N
      nlinarith
  have hlim : Tendsto (fun N => ∑ t ∈ range N, lam ^ t * a t + lam ^ N * v N) atTop
      (𝓝 (∑' t, lam ^ t * a t + 0)) := by
    refine hsum.hasSum.tendsto_sum_nat.add ?_
    have hD := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const D
    rw [zero_mul] at hD
    refine squeeze_zero_norm (fun N => ?_) hD
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 N)]
    exact mul_le_mul_of_nonneg_left (hv N) (pow_nonneg h0 N)
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hpart)

namespace Arena

variable {A : Arena.{u, v}}

/-- The discounted payoff `∑ₜ λᵗ w(eₜ)` of a play. -/
private noncomputable def disc (lam : ℝ) (w : A.Edge → ℝ) (π : A.Play) : ℝ :=
  ∑' t, lam ^ t * w (π.edges t)

private theorem disc_neg (lam : ℝ) (w : A.Edge → ℝ) (π : A.Play) :
    disc lam (fun e => -w e) π = -disc lam w π := by
  simp only [disc, mul_neg, tsum_neg]

variable [Fintype A.Edge] [DecidableEq A.Vertex]

private noncomputable instance (x : A.Vertex) : Fintype (A.Move x) := Subtype.fintype _

private instance (x : A.Vertex) : Nonempty (A.Move x) :=
  ⟨⟨_, (A.total x).choose_spec⟩⟩

/-- One step of the discounted game: the best value `w e + λ f (target e)` over the edges `e`
out of `x`, for the owner of `x` (the largest for `.even`, the smallest for `.odd`). -/
private noncomputable def shapley (lam : ℝ) (w : A.Edge → ℝ) (f : A.Vertex → ℝ)
    (x : A.Vertex) : ℝ :=
  match A.owner x with
  | .even => (univ : Finset (A.Move x)).sup' univ_nonempty fun e => w e + lam * f (A.target e)
  | .odd => (univ : Finset (A.Move x)).inf' univ_nonempty fun e => w e + lam * f (A.target e)

/-- `|sup' F - sup' G|` and `|inf' F - inf' G|` are at most the largest `|F - G|`. -/
private theorem abs_sup'_sub_le {β : Type*} {s : Finset β} (hs : s.Nonempty) {F G : β → ℝ}
    {d : ℝ} (h : ∀ b ∈ s, |F b - G b| ≤ d) :
    |s.sup' hs F - s.sup' hs G| ≤ d ∧ |s.inf' hs F - s.inf' hs G| ≤ d := by
  have hFG : ∀ b ∈ s, F b ≤ G b + d ∧ G b ≤ F b + d := fun b hb => by
    have := abs_le.mp (h b hb)
    constructor <;> linarith
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : s.sup' hs G ≤ s.sup' hs F + d :=
      Finset.sup'_le hs _ fun b hb => ((hFG b hb).2).trans (by linarith [Finset.le_sup' F hb])
    linarith
  · have : s.sup' hs F ≤ s.sup' hs G + d :=
      Finset.sup'_le hs _ fun b hb => ((hFG b hb).1).trans (by linarith [Finset.le_sup' G hb])
    linarith
  · have : s.inf' hs G - d ≤ s.inf' hs F :=
      Finset.le_inf' hs _ fun b hb => by linarith [(hFG b hb).2, Finset.inf'_le G hb]
    linarith
  · have : s.inf' hs F - d ≤ s.inf' hs G :=
      Finset.le_inf' hs _ fun b hb => by linarith [(hFG b hb).1, Finset.inf'_le F hb]
    linarith

variable [Fintype A.Vertex]

private theorem contractingWith_shapley {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (w : A.Edge → ℝ) : ContractingWith lam.toNNReal (shapley (A := A) lam w) := by
  refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0, NNReal.coe_one]; exact h1,
    LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [Real.coe_toNNReal _ h0]
  refine (dist_pi_le_iff (mul_nonneg h0 dist_nonneg)).mpr fun x => ?_
  have hterm : ∀ e ∈ (univ : Finset (A.Move x)),
      |(w e + lam * f (A.target e)) - (w e + lam * g (A.target e))| ≤ lam * dist f g := by
    intro e _
    rw [show (w e + lam * f (A.target e)) - (w e + lam * g (A.target e)) =
      lam * (f (A.target e) - g (A.target e)) by ring, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist f g _) h0
  have := abs_sup'_sub_le univ_nonempty hterm
  rw [Real.dist_eq]
  unfold shapley
  cases A.owner x
  · exact this.1
  · exact this.2

/-- The value of the discounted game with discount `λ`: the fixed point of `shapley λ w`. -/
private noncomputable def discValue {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ) :
    A.Vertex → ℝ :=
  ContractingWith.fixedPoint _ (contractingWith_shapley h0 h1 w)

private theorem shapley_discValue {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ) :
    shapley lam w (discValue h0 h1 w) = discValue h0 h1 w :=
  ContractingWith.fixedPoint_isFixedPt _

omit [Fintype A.Vertex] in
private theorem shapley_even {lam : ℝ} {w : A.Edge → ℝ} {f : A.Vertex → ℝ} {x : A.Vertex}
    (h : A.owner x = .even) : shapley lam w f x =
      (univ : Finset (A.Move x)).sup' univ_nonempty fun e => w e + lam * f (A.target e) := by
  simp only [shapley, h]

omit [Fintype A.Vertex] in
private theorem shapley_odd {lam : ℝ} {w : A.Edge → ℝ} {f : A.Vertex → ℝ} {x : A.Vertex}
    (h : A.owner x = .odd) : shapley lam w f x =
      (univ : Finset (A.Move x)).inf' univ_nonempty fun e => w e + lam * f (A.target e) := by
  simp only [shapley, h]

omit [Fintype A.Vertex] in
/-- An edge out of `x` that is best for the owner of `x` against the values `f`. -/
private theorem exists_best (lam : ℝ) (w : A.Edge → ℝ) (f : A.Vertex → ℝ) (x : A.Vertex) :
    ∃ e : A.Move x, shapley lam w f x = w e + lam * f (A.target e) := by
  cases hx : A.owner x
  · rw [shapley_even hx]
    obtain ⟨e, -, he⟩ := Finset.exists_max_image (univ : Finset (A.Move x))
      (fun e => w e + lam * f (A.target e)) univ_nonempty
    refine ⟨e, le_antisymm (Finset.sup'_le _ _ fun b _ => he b (mem_univ b))
      (Finset.le_sup' (fun e : A.Move x => w e + lam * f (A.target e)) (mem_univ e))⟩
  · rw [shapley_odd hx]
    obtain ⟨e, -, he⟩ := Finset.exists_min_image (univ : Finset (A.Move x))
      (fun e => w e + lam * f (A.target e)) univ_nonempty
    refine ⟨e, le_antisymm (Finset.inf'_le (fun e : A.Move x => w e + lam * f (A.target e))
      (mem_univ e)) (Finset.le_inf' _ _ fun b _ => he b (mem_univ b))⟩

/-- The greedy choice for the discounted game: at each vertex, an edge attaining `shapley`. -/
private noncomputable def greedy {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ)
    (x : A.Vertex) : A.Move x :=
  Classical.choose (exists_best lam w (discValue h0 h1 w) x)

private theorem discValue_eq_greedy {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ)
    (x : A.Vertex) : discValue h0 h1 w x =
      w (greedy h0 h1 w x) + lam * discValue h0 h1 w (A.target (greedy h0 h1 w x)) := by
  unfold greedy
  rw [← Classical.choose_spec (exists_best lam w (discValue h0 h1 w) x)]
  exact (congrFun (shapley_discValue h0 h1 w) x).symm

/-- At a vertex of `.even`, the value is at least the value through any edge; at a vertex of
`.odd`, at most. -/
private theorem discValue_ge {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ)
    (e : A.Edge) (he : A.owner (A.source e) = .even) :
    w e + lam * discValue h0 h1 w (A.target e) ≤ discValue h0 h1 w (A.source e) := by
  rw [← congrFun (shapley_discValue h0 h1 w) (A.source e), shapley_even he]
  exact Finset.le_sup' (fun e' : A.Move (A.source e) =>
    w e' + lam * discValue h0 h1 w (A.target e')) (mem_univ ⟨e, rfl⟩)

private theorem discValue_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ)
    (e : A.Edge) (he : A.owner (A.source e) = .odd) :
    discValue h0 h1 w (A.source e) ≤ w e + lam * discValue h0 h1 w (A.target e) := by
  rw [← congrFun (shapley_discValue h0 h1 w) (A.source e), shapley_odd he]
  exact Finset.inf'_le (fun e' : A.Move (A.source e) =>
    w e' + lam * discValue h0 h1 w (A.target e')) (mem_univ ⟨e, rfl⟩)

private theorem abs_le_sum_abs {α : Type*} [Fintype α] (f : α → ℝ) (a : α) :
    |f a| ≤ ∑ b, |f b| :=
  Finset.single_le_sum (f := fun b => |f b|) (fun _ _ => abs_nonneg _) (mem_univ a)

/-- Against the greedy choice for `.even`, every play from `x` has discounted payoff at least the
value at `x`. -/
private theorem discValue_le_disc {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ)
    (π : A.Play) (hπ : ∀ n, Agrees .even (greedy h0 h1 w) (π.edges n)) :
    discValue h0 h1 w π.start ≤ disc lam w π := by
  rw [← π.vertex_zero]
  refine le_tsum_of_le_add (v := fun n => discValue h0 h1 w (π.vertex n)) h0 h1
    (fun n => abs_le_sum_abs w _) (fun n => abs_le_sum_abs (discValue h0 h1 w) _) fun n => ?_
  have ht := π.target_edges n
  cases hown : A.owner (π.vertex n) with
  | even =>
    have he := hπ n hown
    have := discValue_eq_greedy h0 h1 w (π.vertex n)
    simp only [Play.vertex] at this hown ht ⊢
    rw [← he] at this
    rw [← ht, this]
  | odd =>
    have := discValue_le h0 h1 w (π.edges n) hown
    simp only [Play.vertex] at ht ⊢
    rw [← ht]
    exact this

/-- Against the greedy choice for `.odd`, every play from `x` has discounted payoff at most the
value at `x`. -/
private theorem disc_le_discValue {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (w : A.Edge → ℝ)
    (π : A.Play) (hπ : ∀ n, Agrees .odd (greedy h0 h1 w) (π.edges n)) :
    disc lam w π ≤ discValue h0 h1 w π.start := by
  rw [← π.vertex_zero, ← neg_le_neg_iff, ← disc_neg]
  refine le_tsum_of_le_add (v := fun n => -discValue h0 h1 w (π.vertex n)) h0 h1
    (fun n => by simpa using abs_le_sum_abs w (π.edges n))
    (fun n => by simpa using abs_le_sum_abs (discValue h0 h1 w) (π.vertex n)) fun n => ?_
  have ht := π.target_edges n
  cases hown : A.owner (π.vertex n) with
  | even =>
    have := discValue_ge h0 h1 w (π.edges n) hown
    simp only [Play.vertex] at ht ⊢
    rw [← ht]
    linarith
  | odd =>
    have he := hπ n hown
    have := discValue_eq_greedy h0 h1 w (π.vertex n)
    simp only [Play.vertex] at this hown ht ⊢
    rw [← he] at this
    rw [← ht, this]
    linarith

end Arena

/-! ### Abel limits of eventually periodic sequences -/

private theorem summable_geom_mul {a : ℕ → ℝ} {C lam : ℝ} (ha : ∀ n, |a n| ≤ C) (h0 : 0 ≤ lam)
    (h1 : lam < 1) : Summable fun t => lam ^ t * a t :=
  Summable.of_norm_bounded (g := fun t => C * lam ^ t)
    ((summable_geometric_of_lt_one h0 h1).mul_left C) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t), mul_comm]
      exact mul_le_mul_of_nonneg_right (ha t) (pow_nonneg h0 t)

/-- The normalized discounted sum of an eventually periodic sequence, in closed form. -/
private theorem one_sub_mul_tsum_of_periodic {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C)
    {m p : ℕ} (hp : 0 < p) (hper : ∀ n, m ≤ n → a (n + p) = a n) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) :
    (1 - lam) * ∑' t, lam ^ t * a t =
      (1 - lam) * ∑ t ∈ range m, lam ^ t * a t +
        lam ^ m * ((∑ t ∈ range p, lam ^ t * a (t + m)) / ∑ t ∈ range p, lam ^ t) := by
  set b : ℕ → ℝ := fun t => a (t + m) with hb
  have hbper : ∀ t, b (t + p) = b t := fun t => by
    simp only [hb]
    rw [show t + p + m = t + m + p by omega]
    exact hper _ (by omega)
  have hsa := summable_geom_mul ha h0 h1
  have hsb : Summable fun t => lam ^ t * b t := summable_geom_mul (fun n => ha _) h0 h1
  set T := ∑' t, lam ^ t * b t with hT
  set Q := ∑ t ∈ range p, lam ^ t * b t with hQ
  set G := ∑ t ∈ range p, lam ^ t with hG
  have hsplit1 : ∑' t, lam ^ t * a t = ∑ t ∈ range m, lam ^ t * a t + lam ^ m * T := by
    rw [← hsa.sum_add_tsum_nat_add m, hT, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun t => ?_
    simp only [hb, pow_add]
    ring
  have hsplit2 : T = Q + lam ^ p * T := by
    have h := hsb.sum_add_tsum_nat_add p
    have h' : ∑' t, lam ^ (t + p) * b (t + p) = lam ^ p * T := by
      rw [hT, ← tsum_mul_left]
      refine tsum_congr fun t => ?_
      rw [hbper, pow_add]
      ring
    rw [h'] at h
    rw [hQ]
    linarith
  have hGpos : 0 < G := by
    have : lam ^ 0 ≤ G := Finset.single_le_sum (f := fun t => lam ^ t)
      (fun t _ => pow_nonneg h0 t) (Finset.mem_range.mpr hp)
    simp at this
    linarith
  have hgeom : (1 - lam) * G = 1 - lam ^ p := by
    have := geom_sum_mul lam p
    rw [hG]
    linarith
  have hTG : (1 - lam) * T = Q / G := by
    rw [eq_div_iff hGpos.ne']
    have : T * (1 - lam ^ p) = Q := by linarith
    rw [← hgeom] at this
    linarith
  rw [hsplit1, mul_add, ← mul_assoc, mul_comm (1 - lam) (lam ^ m), mul_assoc, hTG]

/-- For a bounded sequence `a` with `a (n + p) = a n` from `n = m` on (`p ≥ 1`), and discount
factors `λₖ ∈ [0, 1)` tending to `1`, the normalized discounted sums `(1 - λₖ) ∑ₜ λₖᵗ aₜ` tend to
the mean `(a m + ⋯ + a (m + p - 1)) / p` of one period. -/
private theorem tendsto_abel_of_periodic {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) {m p : ℕ}
    (hp : 0 < p) (hper : ∀ n, m ≤ n → a (n + p) = a n) {lams : ℕ → ℝ} (h0 : ∀ k, 0 ≤ lams k)
    (h1 : ∀ k, lams k < 1) (hlim : Tendsto lams atTop (𝓝 1)) :
    Tendsto (fun k => (1 - lams k) * ∑' t, lams k ^ t * a t) atTop
      (𝓝 ((∑ t ∈ range p, a (t + m)) / p)) := by
  have hP : Tendsto (fun k => ∑ t ∈ range m, lams k ^ t * a t) atTop
      (𝓝 (∑ t ∈ range m, a t)) := by
    simpa using tendsto_finsetSum (range m) fun t _ => (hlim.pow t).mul_const (a t)
  have hQ : Tendsto (fun k => ∑ t ∈ range p, lams k ^ t * a (t + m)) atTop
      (𝓝 (∑ t ∈ range p, a (t + m))) := by
    simpa using tendsto_finsetSum (range p) fun t _ => (hlim.pow t).mul_const (a (t + m))
  have hG : Tendsto (fun k => ∑ t ∈ range p, lams k ^ t) atTop (𝓝 (p : ℝ)) := by
    simpa using tendsto_finsetSum (range p) fun t _ => hlim.pow t
  have hone : Tendsto (fun k => 1 - lams k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hlimit := (hone.mul hP).add ((hlim.pow m).mul (hQ.div hG hp'))
  simp only [zero_mul, one_pow, one_mul, zero_add] at hlimit
  refine hlimit.congr fun k => ?_
  rw [one_sub_mul_tsum_of_periodic ha hp hper (h0 k) (h1 k)]
  rfl

/-! ### Lassos and the cycle condition -/

namespace Arena

variable {A : Arena.{u, v}}

/-- The successor of `x` along the choice `g`. -/
private def next (g : (x : A.Vertex) → A.Move x) (x : A.Vertex) : A.Vertex :=
  A.target (g x).val

/-- The play from `x` that follows the choice `g` at every vertex. -/
private def gPlay (g : (x : A.Vertex) → A.Move x) (x : A.Vertex) : A.Play :=
  Play.ofEdges (fun n => (g ((next g)^[n] x)).val) fun n => by
    rw [(g _).property, Function.iterate_succ_apply']
    rfl

private theorem gPlay_edges (g : (x : A.Vertex) → A.Move x) (x : A.Vertex) (n : ℕ) :
    (gPlay g x).edges n = (g ((next g)^[n] x)).val := rfl

private theorem gPlay_start (g : (x : A.Vertex) → A.Move x) (x : A.Vertex) :
    (gPlay g x).start = x :=
  (g x).property

private theorem agrees_choice (p : Player) (g : (x : A.Vertex) → A.Move x) (y : A.Vertex) :
    Agrees p g (g y).val := by
  intro _
  rw [(g y).property]

private theorem agrees_gPlay (p : Player) (g : (x : A.Vertex) → A.Move x) (x : A.Vertex)
    (n : ℕ) : Agrees p g ((gPlay g x).edges n) :=
  agrees_choice p g _

/-- The play that follows a choice from `x` is eventually periodic. -/
private theorem exists_periodic_gPlay [Finite A.Vertex] (g : (x : A.Vertex) → A.Move x)
    (x : A.Vertex) : ∃ m q : ℕ, 0 < q ∧ ∀ n, m ≤ n →
      (gPlay g x).edges (n + q) = (gPlay g x).edges n := by
  have := Fintype.ofFinite A.Vertex
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card A.Vertex + 1) => (next g)^[t] x) (by simp)
  have key : ∀ a b : ℕ, a < b → (next g)^[a] x = (next g)^[b] x →
      ∃ m q : ℕ, 0 < q ∧ ∀ n, m ≤ n → (gPlay g x).edges (n + q) = (gPlay g x).edges n := by
    intro a b hab hfab
    refine ⟨a, b - a, by omega, fun n hn => ?_⟩
    rw [gPlay_edges, gPlay_edges]
    have : (next g)^[n + (b - a)] x = (next g)^[n] x := by
      rw [show n + (b - a) = (n - a) + b by omega, Function.iterate_add_apply, ← hfab,
        ← Function.iterate_add_apply, show n - a + a = n by omega]
    rw [this]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key _ _ h heq
  · exact key _ _ h heq.symm

/-- A play from `x` that agrees with `g` for `p`, visits the start of a closed walk of edges that
agree with `g` at step `n`, and then repeats that closed walk forever. -/
private theorem exists_lasso {p : Player} {g : (x : A.Vertex) → A.Move x} {x : A.Vertex}
    {ρ : A.Play} (hρ0 : ρ.start = x) (hρ : ∀ t, Agrees p g (ρ.edges t)) {n : ℕ}
    {c : ℕ → A.Edge} {q : ℕ} (hq : 0 < q) (hc : IsWalk (Agrees p g) c q)
    (hcl : A.target (c (q - 1)) = A.source (c 0)) (hn : ρ.vertex n = A.source (c 0)) :
    ∃ l : A.Play, l.start = x ∧ (∀ t, Agrees p g (l.edges t)) ∧
      (∀ t, l.edges (t + n) = c (t % q)) ∧ ∀ t, n ≤ t → l.edges (t + q) = l.edges t := by
  let e : ℕ → A.Edge := fun t => if t < n then ρ.edges t else c ((t - n) % q)
  have he_lt : ∀ t, t < n → e t = ρ.edges t := fun t ht => by simp only [e, ht, ↓reduceIte]
  have he_ge : ∀ t, n ≤ t → e t = c ((t - n) % q) := fun t ht => by
    have : ¬ t < n := by omega
    simp only [e, this, ↓reduceIte]
  have hadj : ∀ t, A.target (e t) = A.source (e (t + 1)) := by
    intro t
    by_cases ht1 : t + 1 < n
    · rw [he_lt t (by omega), he_lt (t + 1) ht1]
      exact ρ.adjacent t
    · by_cases ht : t < n
      · have htn : t + 1 = n := by omega
        rw [he_lt t ht, he_ge (t + 1) (by omega), ρ.target_edges, htn, hn,
          show n - n = 0 by omega, Nat.zero_mod]
      · rw [he_ge t (by omega), he_ge (t + 1) (by omega), show t + 1 - n = (t - n) + 1 by omega]
        have hr := Nat.mod_lt (t - n) hq
        by_cases hr1 : (t - n) % q + 1 < q
        · have : ((t - n) + 1) % q = (t - n) % q + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega),
              Nat.mod_eq_of_lt hr1]
          rw [this]
          exact hc.2 _ hr1
        · have hq1 : (t - n) % q = q - 1 := by omega
          have : ((t - n) + 1) % q = 0 := by
            rw [Nat.add_mod, hq1]
            rcases Nat.lt_or_ge 1 q with h1 | h1
            · rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
            · have : q = 1 := by omega
              subst this
              simp
          rw [this, hq1]
          exact hcl
  refine ⟨Play.ofEdges e hadj, ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · simp only [Play.ofEdges_start]
    by_cases hn0 : 0 < n
    · rw [he_lt 0 hn0, ρ.first_edge, hρ0]
    · have : n = 0 := by omega
      subst this
      rw [he_ge 0 le_rfl, Nat.zero_mod, ← hn, Play.vertex_zero, hρ0]
  · simp only [Play.ofEdges_edges]
    by_cases ht : t < n
    · rw [he_lt t ht]; exact hρ t
    · rw [he_ge t (by omega)]; exact hc.1 _ (Nat.mod_lt _ hq)
  · simp only [Play.ofEdges_edges]
    rw [he_ge _ (by omega), Nat.add_sub_cancel]
  · simp only [Play.ofEdges_edges]
    rw [he_ge _ (by omega), he_ge _ ht, show t + q - n = (t - n) + q by omega, Nat.add_mod_right]

private theorem abs_weight_le [Fintype A.Edge] (w : A.Edge → ℝ) (e : A.Edge) :
    |w e| ≤ ∑ e', |w e'| :=
  Finset.single_le_sum (f := fun e' => |w e'|) (fun _ _ => abs_nonneg _) (mem_univ e)

/-- If, for discount factors tending to `1`, the play that follows `g` from `x` has the smallest
discounted payoff among the plays from `x` that agree with `g` for `p`, then every such play has
lower mean payoff at least the Abel limit `L` of the play that follows `g`. -/
private theorem le_meanPayoffInf_of_disc_le [Finite A.Vertex] [Finite A.Edge] {p : Player}
    (g : (x : A.Vertex) → A.Move x) (w : A.Edge → ℝ) {lams : ℕ → ℝ} (h0 : ∀ k, 0 ≤ lams k)
    (h1 : ∀ k, lams k < 1) (hlim : Tendsto lams atTop (𝓝 1)) (x : A.Vertex) {L : ℝ}
    (hL : Tendsto (fun k => (1 - lams k) * disc (lams k) w (gPlay g x)) atTop (𝓝 L))
    (hopt : ∀ k (ρ : A.Play), ρ.start = x → (∀ n, Agrees p g (ρ.edges n)) →
      disc (lams k) w (gPlay g x) ≤ disc (lams k) w ρ)
    (π : A.Play) (hπ0 : π.start = x) (hπ : ∀ n, Agrees p g (π.edges n)) :
    (L : EReal) ≤ meanPayoffInf fun n => w (π.edges n) := by
  have := Fintype.ofFinite A.Edge
  let S : A.Edge → Prop := fun e => Agrees p g e ∧ ∃ (ρ : A.Play) (n : ℕ), ρ.start = x ∧
    (∀ t, Agrees p g (ρ.edges t)) ∧ ρ.vertex n = A.source e
  refine le_meanPayoffInf_of_closedWalk S w L ?_ π fun n => ⟨hπ n, π, n, hπ0, hπ, rfl⟩
  intro c q hq hc1 hc2 hcl
  have hc : IsWalk S c q := ⟨hc1, hc2⟩
  obtain ⟨ρ, n, hρ0, hρ, hn⟩ := (hc.1 0 hq).2
  obtain ⟨l, hl0, hlag, hledges, hlper⟩ := exists_lasso hρ0 hρ hq
    ⟨fun t ht => (hc.1 t ht).1, hc.2⟩ hcl hn
  have hA := tendsto_abel_of_periodic (a := fun t => w (l.edges t)) (m := n)
    (fun t => abs_weight_le w (l.edges t)) hq
    (fun t ht => by simp only [hlper t ht]) h0 h1 hlim
  have hle : ∀ k, (1 - lams k) * disc (lams k) w (gPlay g x) ≤
      (1 - lams k) * ∑' t, lams k ^ t * w (l.edges t) :=
    fun k => mul_le_mul_of_nonneg_left (hopt k l hl0 hlag) (by linarith [h1 k])
  have hLle := le_of_tendsto_of_tendsto' hL hA hle
  have hsum : ∑ t ∈ range q, w (l.edges (t + n)) = ∑ t ∈ range q, w (c t) :=
    Finset.sum_congr rfl fun t ht => by rw [hledges, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
  rw [hsum, le_div_iff₀ (by exact_mod_cast hq)] at hLle
  linarith

/-! ### Positional determinacy -/

/-- Discount factors `1 - 1 / (k + 2)`, which tend to `1`. -/
private noncomputable def lamSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

private theorem lamSeq_nonneg (k : ℕ) : 0 ≤ lamSeq k := by
  have : 1 / ((k : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  unfold lamSeq
  linarith

private theorem lamSeq_lt_one (k : ℕ) : lamSeq k < 1 := by
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  unfold lamSeq
  linarith

private theorem tendsto_lamSeq : Tendsto lamSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    h1.inv_tendsto_atTop.congr fun k => by simp [one_div]
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at this
  exact this

/-- Some choice is greedy for infinitely many of the discount factors `lamSeq k`. -/
private theorem exists_common_greedy [Fintype A.Vertex] [Fintype A.Edge] [DecidableEq A.Vertex]
    (w : A.Edge → ℝ) : ∃ (g : (x : A.Vertex) → A.Move x) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k, greedy (lamSeq_nonneg (φ k)) (lamSeq_lt_one (φ k)) w = g := by
  let f : ℕ → (x : A.Vertex) → A.Move x := fun k => greedy (lamSeq_nonneg k) (lamSeq_lt_one k) w
  have hfin : Finite ((x : A.Vertex) → A.Move x) := Pi.finite
  obtain ⟨g, hg⟩ := Finite.exists_infinite_fiber f
  let S : Set ℕ := f ⁻¹' {g}
  have hinf : S.Infinite := Set.infinite_coe_iff.mp hg
  refine ⟨g, Nat.nth (· ∈ S), Nat.nth_strictMono hinf, fun k => ?_⟩
  have hmem : Nat.nth (· ∈ S) k ∈ S := Nat.nth_mem_of_infinite hinf k
  exact hmem

/-- **Positional determinacy of mean-payoff games.** In an arena with finitely many vertices and
finitely many edges, with real weights `w` on the edges, there are values `val` and positional
strategies `σ` of `.even` and `τ` of `.odd` such that every play consistent with `σ` has lower
mean payoff at least `val` at its start, and every play consistent with `τ` has upper mean payoff
at most `val` at its start.

Source's version: for integer weights, `MeanPayoff⁻` and `MeanPayoff⁺` are uniformly
bi-positional over finite arenas, and the games with these two objectives have the same values,
so a positional strategy is optimal in one of them if and only if it is optimal in the other.

Source: A. Casares, P. Ohlmann and P. Vandenhove, "Positionality and memory", Chapter 4 of
N. Fijalkow (ed.), *Games on Graphs*, numbering of arXiv:2305.10546v2, Theorem 4.4;
N. Fijalkow and B. Monmege, "Games with payoffs", Chapter 5 of the same book, Corollary 5.1;
the extension to real weights is derived here. -/
theorem exists_positional_optimal [Finite A.Vertex] [Finite A.Edge] (w : A.Edge → ℝ) :
    ∃ (val : A.Vertex → ℝ) (σ : A.Strategy .even) (τ : A.Strategy .odd),
      IsPositional σ ∧ IsPositional τ ∧
      (∀ π : A.Play, Consistent σ π →
        (val π.start : EReal) ≤ meanPayoffInf fun n => w (π.edges n)) ∧
      ∀ π : A.Play, Consistent τ π → meanPayoffSup (fun n => w (π.edges n)) ≤ val π.start := by
  classical
  have := Fintype.ofFinite A.Vertex
  have := Fintype.ofFinite A.Edge
  obtain ⟨g, φ, hφ, hg⟩ := exists_common_greedy w
  set lams : ℕ → ℝ := fun k => lamSeq (φ k) with hlams
  have h0 : ∀ k, 0 ≤ lams k := fun k => lamSeq_nonneg _
  have h1 : ∀ k, lams k < 1 := fun k => lamSeq_lt_one _
  have hlim : Tendsto lams atTop (𝓝 1) := tendsto_lamSeq.comp hφ.tendsto_atTop
  have hval : ∀ x, ∃ L, Tendsto (fun k => (1 - lams k) * disc (lams k) w (gPlay g x)) atTop
      (𝓝 L) := by
    intro x
    obtain ⟨m, q, hq, hper⟩ := exists_periodic_gPlay g x
    exact ⟨_, tendsto_abel_of_periodic (a := fun t => w ((gPlay g x).edges t)) (m := m)
      (fun t => abs_weight_le w ((gPlay g x).edges t)) hq (fun t ht => by simp only [hper t ht])
      h0 h1 hlim⟩
  choose val hval using hval
  have hdisc : ∀ k x, disc (lams k) w (gPlay g x) = discValue (h0 k) (h1 k) w x := by
    intro k x
    have hgk : greedy (h0 k) (h1 k) w = g := hg k
    refine le_antisymm ?_ ?_
    · have := disc_le_discValue (h0 k) (h1 k) w (gPlay g x)
        (fun n => by rw [hgk]; exact agrees_gPlay _ g x n)
      rwa [gPlay_start] at this
    · have := discValue_le_disc (h0 k) (h1 k) w (gPlay g x)
        (fun n => by rw [hgk]; exact agrees_gPlay _ g x n)
      rwa [gPlay_start] at this
  refine ⟨val, positional .even g, positional .odd g, isPositional_positional _ _,
    isPositional_positional _ _, fun π hπ => ?_, fun π hπ => ?_⟩
  · have hag := (consistent_positional_iff .even g π).mp hπ
    refine le_meanPayoffInf_of_disc_le g w h0 h1 hlim π.start (hval π.start)
      (fun k ρ hρ0 hρ => ?_) π rfl hag
    rw [hdisc, ← hρ0]
    have hgk : greedy (h0 k) (h1 k) w = g := hg k
    exact discValue_le_disc (h0 k) (h1 k) w ρ (by rw [hgk]; exact hρ)
  · have hag := (consistent_positional_iff .odd g π).mp hπ
    have hneg : Tendsto (fun k => (1 - lams k) * disc (lams k) (fun e => -w e) (gPlay g π.start))
        atTop (𝓝 (-val π.start)) := by
      have := (hval π.start).neg
      refine this.congr fun k => ?_
      rw [disc_neg, mul_neg]
    have key := le_meanPayoffInf_of_disc_le (p := .odd) g (fun e => -w e) h0 h1 hlim π.start hneg
      (fun k ρ hρ0 hρ => by
        rw [disc_neg, disc_neg, neg_le_neg_iff, hdisc, ← hρ0]
        have hgk : greedy (h0 k) (h1 k) w = g := hg k
        exact disc_le_discValue (h0 k) (h1 k) w ρ (by rw [hgk]; exact hρ)) π rfl hag
    rw [meanPayoffSup_eq_neg_meanPayoffInf_neg]
    rw [EReal.neg_le]
    simpa using key

/-- The play that takes the edge `e` and then continues with the play `ρ` from the target of
`e`. -/
private def Play.cons (e : A.Edge) (ρ : A.Play) (he : A.target e = ρ.start) : A.Play :=
  Play.ofEdges (fun n => Nat.casesOn n e fun n => ρ.edges n) fun n => by
    cases n with
    | zero => exact he.trans ρ.first_edge.symm
    | succ n => exact ρ.adjacent n

/-- A play consistent with a positional strategy of `p` stays consistent with it after an edge
out of a vertex that `p` does not own is put in front. -/
private theorem consistent_cons {p : Player} {σ : A.Strategy p} (hσ : IsPositional σ)
    {ρ : A.Play} (hρ : Consistent σ ρ) {e : A.Edge} (he : A.target e = ρ.start)
    (hown : A.owner (A.source e) ≠ p) : Consistent σ (Play.cons e ρ he) := by
  intro n owns
  cases n with
  | zero => exact absurd owns hown
  | succ n =>
    have hl : ((Play.cons e ρ he).prefix (n + 1)).last = (ρ.prefix n).last :=
      ((Play.cons e ρ he).move (n + 1)).property.symm.trans (ρ.move n).property
    have owns' : A.owner (ρ.prefix n).last = p := hl ▸ owns
    rw [hσ _ _ owns owns' hl]
    exact hρ n owns'

private theorem value_along_edge [Finite A.Edge] {w : A.Edge → ℝ} {val : A.Vertex → ℝ}
    {σ : A.Strategy .even} {τ : A.Strategy .odd} (hσ : IsPositional σ) (hτ : IsPositional τ)
    (hlow : ∀ π : A.Play, Consistent σ π →
      (val π.start : EReal) ≤ meanPayoffInf fun n => w (π.edges n))
    (hup : ∀ π : A.Play, Consistent τ π → meanPayoffSup (fun n => w (π.edges n)) ≤ val π.start)
    (e : A.Edge) :
    (A.owner (A.source e) = .even → val (A.target e) ≤ val (A.source e)) ∧
      (A.owner (A.source e) = .odd → val (A.source e) ≤ val (A.target e)) := by
  have := Fintype.ofFinite A.Edge
  let ρ := outcome σ τ (A.target e)
  have hρ := outcome_consistent σ τ (A.target e)
  have hstart : ρ.start = A.target e := rfl
  have hinf := meanPayoffInf_shift (fun n => w ((Play.cons e ρ hstart.symm).edges n)) 1
  have hsup := meanPayoffSup_shift (fun n => w ((Play.cons e ρ hstart.symm).edges n)) 1
  change meanPayoffInf (fun t => w (ρ.edges t)) = _ at hinf
  change meanPayoffSup (fun t => w (ρ.edges t)) = _ at hsup
  constructor
  · intro hown
    have h1 := hlow ρ hρ.1
    have h2 := hup _ (consistent_cons hτ hρ.2 hstart.symm (by rw [hown]; decide))
    rw [← hsup] at h2
    have := h1.trans ((meanPayoffInf_le_meanPayoffSup _).trans h2)
    exact EReal.coe_le_coe_iff.mp this
  · intro hown
    have h1 := hlow _ (consistent_cons hσ hρ.1 hstart.symm (by rw [hown]; decide))
    have h2 := hup ρ hρ.2
    rw [← hinf] at h1
    have := h1.trans ((meanPayoffInf_le_meanPayoffSup _).trans h2)
    exact EReal.coe_le_coe_iff.mp this

-- Let `val`, `σ` and `τ` be values and positional strategies as in `exists_positional_optimal`,
-- for edge weights `w` on an arena with finitely many edges. Along an edge `e` out of a vertex of
-- `.even`, the value does not increase: `val (target e) ≤ val (source e)`.
theorem value_target_le_of_owner_even [Finite A.Edge] {w : A.Edge → ℝ} {val : A.Vertex → ℝ}
    {σ : A.Strategy .even} {τ : A.Strategy .odd} (hσ : IsPositional σ) (hτ : IsPositional τ)
    (hlow : ∀ π : A.Play, Consistent σ π →
      (val π.start : EReal) ≤ meanPayoffInf fun n => w (π.edges n))
    (hup : ∀ π : A.Play, Consistent τ π → meanPayoffSup (fun n => w (π.edges n)) ≤ val π.start)
    {e : A.Edge} (he : A.owner (A.source e) = .even) : val (A.target e) ≤ val (A.source e) :=
  (value_along_edge hσ hτ hlow hup e).1 he

-- Along an edge `e` out of a vertex of `.odd`, such a value does not decrease:
-- `val (source e) ≤ val (target e)`.
theorem value_source_le_of_owner_odd [Finite A.Edge] {w : A.Edge → ℝ} {val : A.Vertex → ℝ}
    {σ : A.Strategy .even} {τ : A.Strategy .odd} (hσ : IsPositional σ) (hτ : IsPositional τ)
    (hlow : ∀ π : A.Play, Consistent σ π →
      (val π.start : EReal) ≤ meanPayoffInf fun n => w (π.edges n))
    (hup : ∀ π : A.Play, Consistent τ π → meanPayoffSup (fun n => w (π.edges n)) ≤ val π.start)
    {e : A.Edge} (he : A.owner (A.source e) = .odd) : val (A.source e) ≤ val (A.target e) :=
  (value_along_edge hσ hτ hlow hup e).2 he

-- A play is consistent with a positional strategy exactly when, at every step from a vertex of
-- its player, it takes the edge that the strategy chooses after the zero-edge history at that
-- vertex.
theorem consistent_iff_of_isPositional {p : Player} {σ : A.Strategy p} (hσ : IsPositional σ)
    (π : A.Play) : Consistent σ π ↔ ∀ n (owns : A.owner (A.source (π.edges n)) = p),
      (σ (History.nil A (A.source (π.edges n))) owns).val = π.edges n := by
  have hlast : ∀ n, (π.prefix n).last = A.source (π.edges n) := fun n => (π.move n).property.symm
  constructor
  · intro h n owns
    rw [hσ (History.nil A (A.source (π.edges n))) (π.prefix n) owns (by rw [hlast]; exact owns)
      (hlast n).symm]
    exact h n _
  · intro h n owns
    rw [hσ (π.prefix n) (History.nil A (A.source (π.edges n))) owns
      (by rw [← hlast]; exact owns) (hlast n)]
    exact h n _

end Arena

/-- **Mean-payoff threshold objective.** The infinite sequences of real weights whose lower mean
payoff is at least `x`.

Source: introduced here, for the objective `Φ≥x` of N. Fijalkow, "Introduction", Chapter 1 of
N. Fijalkow (ed.), *Games on Graphs*, numbering of arXiv:2305.10546v2, §1.9, which is stated
there for a quantitative objective `Φ` and a real threshold `x`, the objectives of Chapter 5,
such as `MeanPayoff⁻` (§5.2), being on integer weights. -/
def meanPayoffAtLeast (x : ℝ) : Set (ωSequence ℝ) := {ρ | (x : EReal) ≤ meanPayoffInf ρ}

/-- **Positional determinacy of mean-payoff threshold games.** For every real threshold `x`, on
every arena with finitely many vertices and finitely many edges, for every real coloring of the
edges and from every vertex, one player wins the objective "lower mean payoff at least `x`" with
a positional strategy.

Source's version: for integer weights, mean-payoff games are bi-positionally determined, from
the uniform bi-positionality of `MeanPayoff⁻` over finite arenas: whoever has a strategy ensuring
a threshold from a vertex has a positional one.

Source: N. Fijalkow and B. Monmege, "Games with payoffs", Chapter 5 of N. Fijalkow (ed.),
*Games on Graphs*, numbering of arXiv:2305.10546v2, §5.2; A. Casares, P. Ohlmann and
P. Vandenhove, "Positionality and memory", Chapter 4 of the same book, Theorem 4.4, with
Definition 1.10 of N. Fijalkow, "Introduction", Chapter 1 of the same book; the extension to real
weights is derived here. -/
theorem Arena.biPositionallyDetermined_meanPayoffAtLeast (x : ℝ) :
    Arena.BiPositionallyDetermined (meanPayoffAtLeast x) := by
  intro G _ _ c v
  obtain ⟨val, σ, τ, hσ, hτ, hlow, hup⟩ := Arena.exists_positional_optimal (A := G) c
  by_cases hx : x ≤ val v
  · refine Or.inl ⟨σ, hσ, fun π hπ0 hπ => ?_⟩
    change (x : EReal) ≤ meanPayoffInf fun n => c (π.edges n)
    have h := hlow π hπ
    rw [hπ0] at h
    exact (EReal.coe_le_coe_iff.mpr hx).trans h
  · refine Or.inr ⟨τ, hτ, fun π hπ0 hπ h => ?_⟩
    change (x : EReal) ≤ meanPayoffInf (fun n => c (π.edges n)) at h
    have h' := hup π hπ
    rw [hπ0] at h'
    exact hx (EReal.coe_le_coe_iff.mp (h.trans ((meanPayoffInf_le_meanPayoffSup _).trans h')))

end Cslib.Games
