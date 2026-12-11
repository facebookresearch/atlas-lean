/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MoranAmplifierBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.DeriveFintype
import MathlibExt.Probability.MarkovChain.AbsorptionComparison

/-!
# The Moran process on megastars

We use the birth-death transition matrix on directed unit-weight arcs. The two absorbing
probabilities add to one from every mutant set. The general digraph bound on extinction
also gives the obstruction for *every* choice of megastar parameters. For the particular
family in Definition 5, we give the analytic implication from the quantitative estimate to
strong amplification; the quantitative estimate itself is a separate target.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.Megastar

open Finset Filter Topology
open Domains.Biology.Ecology.BdDbMoran
open Domains.Biology.Ecology.MoranAmplifierBounds
open Domains.Biology.Ecology.DeathBirthMoran (fitness)

/-- **Vertices of a megastar.**
For natural numbers `k, ℓ, m`, there is one centre and, for each of `ℓ` branches, `m` reservoir
vertices, one feeder and `k` clique vertices. Empty index types contribute no vertices; the
source takes all three parameters positive.

Sources: Galanis, Göbel, Goldberg, Lapinskas and Richerby, *Amplifiers for the Moran Process*,
arXiv:1512.05632v2, §1.1.3. -/
inductive Vertex (k ℓ m : ℕ) where
  | centre
  | reservoir (i : Fin ℓ) (a : Fin m)
  | feeder (i : Fin ℓ)
  | clique (i : Fin ℓ) (b : Fin k)
  deriving DecidableEq, Fintype, Inhabited

variable {k ℓ m : ℕ}

/-- **Number of vertices of a megastar.**
For natural numbers `k, ℓ, m`, the vertex count is `ℓ (m + k + 1) + 1`, including when an
index type is empty.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, §6, p. 56;
the count for zero parameters follows from the same disjoint union. -/
theorem card_vertex (k ℓ m : ℕ) : Fintype.card (Vertex k ℓ m) = ℓ * (m + k + 1) + 1 := by
  rw [← Fintype.card_congr (Vertex.proxyTypeEquiv k ℓ m)]
  simp [Vertex.proxyType]
  ring

private theorem reservoir_injective : Function.Injective
    (fun p : Fin ℓ × Fin m => Vertex.reservoir (k := k) p.1 p.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  simpa using h

private theorem clique_injective (i : Fin ℓ) :
    Function.Injective (Vertex.clique (m := m) (k := k) i) := by
  intro a b h
  simpa using h

/-- **Out-neighbours in the directed megastar.**
For natural `k, ℓ, m`, the centre points to every reservoir vertex. A reservoir points to its
own feeder; a feeder points to its entire clique; a clique vertex points to the centre and
the other vertices of its own clique. There are no other arcs.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, §1.1.3
(defined there for positive parameters). -/
def outNeighbors : Vertex k ℓ m → Finset (Vertex k ℓ m)
  | .centre => (univ : Finset (Fin ℓ × Fin m)).image fun p => .reservoir p.1 p.2
  | .reservoir i _ => {.feeder i}
  | .feeder i => univ.image (Vertex.clique i)
  | .clique i b => insert .centre ((univ.erase b).image (Vertex.clique i))

/-- **Arc relation of the megastar.**
For natural `k, ℓ, m` and vertices `u, v`, there is an arc from `u` to `v` exactly when `v`
belongs to the out-neighbour set of `u`.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, §1.1.3. -/
abbrev Adj (u v : Vertex k ℓ m) : Prop := v ∈ outNeighbors u

/-- **Out-degrees in the megastar.**
For natural `k, ℓ, m`, the centre has out-degree `ℓm`, each reservoir vertex has out-degree
one, and each feeder and each clique vertex has out-degree `k`.

Sources: derived from Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2,
§1.1.3. -/
theorem card_outNeighbors (u : Vertex k ℓ m) : (outNeighbors u).card =
    match u with
    | .centre => ℓ * m
    | .reservoir .. => 1
    | .feeder _ | .clique .. => k := by
  cases u with
  | centre => simp [outNeighbors, card_image_of_injective _ reservoir_injective]
  | reservoir i a => simp [outNeighbors]
  | feeder i => simp [outNeighbors, card_image_of_injective _ (clique_injective i)]
  | clique i b =>
    have h : (Vertex.centre : Vertex k ℓ m) ∉ (univ.erase b).image (Vertex.clique i) := by simp
    rw [outNeighbors, card_insert_of_notMem h, card_image_of_injective _ (clique_injective i),
      card_erase_add_one (mem_univ b)]
    simp

private theorem loopless (u : Vertex k ℓ m) : ¬ Adj u u := by
  cases u <;> simp [Adj, outNeighbors]

/-- **Directed reachability on a megastar.**
If `k` and `m` are positive, any vertex can reach any other by directed arcs, for every natural
branch count `ℓ`. If `ℓ = 0` the centre is the only vertex.

Sources: derived from Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2,
§1.1.3. -/
theorem stronglyConnected (hk : 0 < k) (hm : 0 < m) (u v : Vertex k ℓ m) :
    Relation.ReflTransGen Adj u v := by
  let a : Fin m := ⟨0, hm⟩
  let b : Fin k := ⟨0, hk⟩
  have cr (i : Fin ℓ) (x : Fin m) : Adj (.centre : Vertex k ℓ m) (.reservoir i x) :=
    mem_image.mpr ⟨(i, x), mem_univ _, rfl⟩
  have rf (i : Fin ℓ) (x : Fin m) : Adj (.reservoir i x : Vertex k ℓ m) (.feeder i) := by
    simp [Adj, outNeighbors]
  have fq (i : Fin ℓ) (x : Fin k) : Adj (.feeder i : Vertex k ℓ m) (.clique i x) :=
    mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have qc (i : Fin ℓ) (x : Fin k) : Adj (.clique i x : Vertex k ℓ m) .centre :=
    mem_insert_self ..
  have toCentre : Relation.ReflTransGen Adj u .centre := by
    cases u with
    | centre => exact .refl
    | reservoir i x => exact ((Relation.ReflTransGen.single (rf i x)).tail (fq i b)).tail (qc i b)
    | feeder i => exact (Relation.ReflTransGen.single (fq i b)).tail (qc i b)
    | clique i x => exact .single (qc i x)
  apply toCentre.trans
  cases v with
  | centre => exact .refl
  | reservoir i x => exact .single (cr i x)
  | feeder i => exact (Relation.ReflTransGen.single (cr i a)).tail (rf i a)
  | clique i x => exact ((Relation.ReflTransGen.single (cr i a)).tail (rf i a)).tail (fq i x)

private theorem sum_weight (u : Vertex k ℓ m) :
    ∑ v, adjWeight Adj u v = (outNeighbors u).card := by
  simp [adjWeight]

/-- **One-step reproduction along a megastar arc.**
For natural `k, ℓ, m`, real `r`, mutant set `S` and vertices `u, v`, the birth-death pair weight
is zero off an arc. On an arc it is the fitness of `u` (`r` for a mutant, one otherwise) divided
by total fitness times out-degree. Division by zero gives zero in the total formula; with positive
parameters and positive `r` these are probabilities. All pairs leading to the same new mutant set
contribute to its transition probability in `bdMatrix`.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, §§1, 1.1.3. -/
theorem reproductionWeight (r : ℝ) (S : Finset (Vertex k ℓ m)) (u v : Vertex k ℓ m) :
    bdWeight (adjWeight Adj) r S u v = if Adj u v then
      fitness r S u / ((∑ w, fitness r S w) * (outNeighbors u).card) else 0 := by
  rw [bdWeight, sum_weight]
  by_cases h : Adj u v
  · simp [adjWeight, h, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · simp [adjWeight, h]

private theorem row_pos (hk : 0 < k) (hℓ : 0 < ℓ) (hm : 0 < m) (u : Vertex k ℓ m) :
    0 < ∑ v, adjWeight Adj u v := by
  rw [sum_weight, Nat.cast_pos, card_outNeighbors]
  cases u <;> simp_all

private theorem weight_nonneg (u v : Vertex k ℓ m) : 0 ≤ adjWeight Adj u v := by
  unfold adjWeight
  split_ifs <;> norm_num

/-- **Stochasticity of the megastar transition matrix.**
For positive `k, ℓ, m` and positive mutant fitness `r`, the birth-death matrix on mutant sets
has nonnegative entries and every row sums to one.

Sources: derived from the update rule of Galanis et al., *Amplifiers for the Moran Process*,
arXiv:1512.05632v2, §§1, 1.1.3. -/
theorem transition_stochastic (hk : 0 < k) (hℓ : 0 < ℓ) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    bdMatrix (adjWeight (Adj (k := k) (ℓ := ℓ) (m := m))) r ∈ Matrix.rowStochastic ℝ _ :=
  bdMatrix_mem_rowStochastic weight_nonneg hr (row_pos hk hℓ hm)

/-- **Fixation and extinction exhaust the outcomes on a megastar.**
For positive `k, ℓ, m`, positive mutant fitness `r` and any initial mutant set `S`, the limiting
probabilities of the full and empty mutant sets add to one. The limits are taken along powers
of the directed birth-death matrix with unit arc weights.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, §1 (absorption
on strongly connected digraphs) and §1.1.3. -/
theorem fixation_add_extinction (hk : 0 < k) (hℓ : 0 < ℓ) (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (S : Finset (Vertex k ℓ m)) :
    let P := bdMatrix (adjWeight (Adj (k := k) (ℓ := ℓ) (m := m))) r
    fixationProbFrom P S + extinctionProbFrom P S = 1 := by
  let p := bdWeight (adjWeight (Adj (k := k) (ℓ := ℓ) (m := m))) r
  let P := replacementMatrix p
  have hp : ∀ T u v, 0 ≤ p T u v := bdWeight_nonneg weight_nonneg hr
  have hs : ∀ T, ∑ u, ∑ v, p T u v = 1 := sum_bdWeight hr (row_pos hk hℓ hm)
  have grow (T : Finset (Vertex k ℓ m)) (hne : T ≠ ∅) (hproper : T ≠ univ) :
      ∃ u ∈ T, ∃ v ∉ T, 0 < p T u v := by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    by_contra! h
    have closed {u v} (hu : u ∈ T) (huv : Adj u v) : v ∈ T := by
      by_contra hv
      exact (not_lt_of_ge (h u hu v hv))
        (bdWeight_pos weight_nonneg hr T (by simp [adjWeight, huv]))
    apply hproper
    apply eq_univ_of_forall
    intro y
    induction stronglyConnected hk hm x y with
    | refl => exact hx
    | tail _ he ih => exact closed ih he
  let B : Finset (Finset (Vertex k ℓ m)) := {univ, ∅}
  have h := Matrix.sum_limUnder_pow_apply_eq_one (P := P) (B := B)
    (transition_stochastic hk hℓ hm hr) (by
      intro b hb
      simp only [B, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact replacementMatrix_univ_univ hs
      · exact replacementMatrix_empty_empty hs) (by
      intro t ht
      obtain ⟨n, hn⟩ := exists_pow_pos_univ hp hs grow
        (S := t) (fun e => ht (by simp [e, B]))
      exact ⟨n, univ, by simp [B], hn⟩) S
  simpa only [B, sum_pair univ_nonempty.ne_empty, fixationProbFrom, extinctionProbFrom, P, p,
    bdMatrix] using h

/-- **Fixation probability from one uniformly placed megastar mutant.**
For positive `k, ℓ, m` and positive fitness `r`, the average over vertices of the fixation
probability from the corresponding singleton is one minus the uniform-singleton extinction
probability. Both probabilities refer to the same unit-weight directed birth-death chain.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, §1, applied
to the megastar of §1.1.3. -/
theorem uniform_fixation_eq_one_sub_extinction (hk : 0 < k) (hℓ : 0 < ℓ) (hm : 0 < m)
    {r : ℝ} (hr : 0 < r) :
    let adj := Adj (k := k) (ℓ := ℓ) (m := m)
    (∑ v : Vertex k ℓ m, fixationProbFrom (bdMatrix (adjWeight adj) r) {v}) /
      Fintype.card (Vertex k ℓ m) = 1 - moranExtinctionProb adj r := by
  dsimp only
  apply eq_sub_of_add_eq
  rw [moranExtinctionProb, ← add_div, ← sum_add_distrib]
  simp only [fixation_add_extinction hk hℓ hm hr, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- **Quantitative obstruction to faster amplification by megastars.**
For positive `k, ℓ, m`, fitness `r > 1` and `n` vertices, extinction from one uniformly placed
mutant has probability strictly greater than `1 / (52 r² √n)`. Thus no unbounded family of
megastars meets that extinction bound eventually.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, Theorems 11
and 119 (non-strict pointwise bound); strictness here follows from Goldberg et al.,
*Asymptotically optimal amplifiers for the Moran process*, arXiv:1611.04209v4, Theorem 1. -/
theorem extinction_gt_inverse_sqrt (hk : 0 < k) (hℓ : 0 < ℓ) (hm : 0 < m) {r : ℝ} (hr : 1 < r) :
    let n := Fintype.card (Vertex k ℓ m)
    1 / (52 * r ^ 2 * Real.sqrt n) < moranExtinctionProb (Adj (k := k) (ℓ := ℓ) (m := m)) r := by
  have hn : 2 ≤ Fintype.card (Vertex k ℓ m) := by
    rw [card_vertex]
    have := Nat.mul_pos hℓ (show 0 < m + k + 1 by omega)
    omega
  have bound := (moranExtinctionProb_lower_bounds hr hn).1 Adj loopless (stronglyConnected hk hm)
  have hroot : 0 < Real.sqrt (Fintype.card (Vertex k ℓ m)) := Real.sqrt_pos.2 (by positivity)
  have hc : 5 * r ≤ 52 * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  exact (one_div_le_one_div_of_le (mul_pos (by linarith) hroot)
    (mul_le_mul_of_nonneg_right hc hroot.le)).trans_lt bound

/-- **Clique size in the distinguished megastar family.**
For natural `ℓ`, take the natural ceiling of `(log ℓ)^23`, where `log` is the natural logarithm.
The family in the source uses only `ℓ ≥ 2` and has reservoir size `ℓ`.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, Definition 5. -/
noncomputable def cliqueSize (ℓ : ℕ) : ℕ := ⌈(Real.log ℓ) ^ 23⌉₊

/-- **Strong amplification follows from the megastar extinction estimate.**
Fix real `r > 1`. Suppose that beyond a vertex-count threshold `N`, every member with `ℓ ≥ 2`
of the family with `m = ℓ` and `k = ⌈(log ℓ)^23⌉` has extinction probability at most
`(log n)^23 / √n`, where `n` is its order. Then extinction from one uniformly placed mutant
tends to zero as the number of branches tends to infinity.

Sources: Galanis et al., *Amplifiers for the Moran Process*, arXiv:1512.05632v2, Definition 5,
Theorem 6 and Corollary 7. This implication does not assume a rate uniform in `r`. -/
theorem tendsto_extinction_of_bound {r : ℝ} (hr : 1 < r)
    (h : ∃ N : ℕ, ∀ ℓ ≥ 2, let n := Fintype.card (Vertex (cliqueSize ℓ) ℓ ℓ)
      N ≤ n → moranExtinctionProb (Adj (k := cliqueSize ℓ) (ℓ := ℓ) (m := ℓ)) r ≤
        (Real.log n) ^ 23 / Real.sqrt n) :
    Tendsto (fun ℓ => moranExtinctionProb (Adj (k := cliqueSize ℓ) (ℓ := ℓ) (m := ℓ)) r)
      atTop (𝓝 0) := by
  let n (ℓ : ℕ) := Fintype.card (Vertex (cliqueSize ℓ) ℓ ℓ)
  have hsize : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro ℓ
    simp only [n, card_vertex, id_eq]
    exact (Nat.le_mul_of_pos_right ℓ (Nat.succ_pos _)).trans (Nat.le_succ _)
  have hrate : Tendsto (fun ℓ => (Real.log (n ℓ)) ^ 23 / Real.sqrt (n ℓ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (23 : ℕ) (s := 1 / 2) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hsize)
  obtain ⟨N, h⟩ := h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
  · filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    have hlog : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ℓ by omega))
    have hp : 0 < cliqueSize ℓ := Nat.ceil_pos.mpr (pow_pos hlog _)
    have hb := extinction_gt_inverse_sqrt hp (by omega : 0 < ℓ) (by omega : 0 < ℓ) hr
    exact (show 0 ≤ 1 / (52 * r ^ 2 * Real.sqrt (Fintype.card (Vertex (cliqueSize ℓ) ℓ ℓ)))
      by positivity).trans hb.le
  · filter_upwards [eventually_ge_atTop 2, hsize.eventually_ge_atTop N] with ℓ hℓ hn
    exact h ℓ hℓ hn

end Domains.Biology.PopulationDynamics.Megastar
