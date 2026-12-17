/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BdDbMoran
public import Domains.Biology.Ecology.MoranPhaseTransition
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Domains.Biology.Ecology.StarGraphMoran
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Lower bounds on the extinction probability of the Moran process on graphs

In the Moran process on a digraph `G` with `n` vertices (Bd updating, as in
`Domains.Biology.Ecology.BdDbMoran.bdMatrix` with unit arc weights), mutants have fitness `r > 1`
and non-mutants fitness `1`; at each step a vertex is chosen with probability proportional to its
fitness and its type is copied onto a uniformly random out-neighbour. Started from one mutant at a
uniformly random vertex, the mutants go extinct with probability `ℓ_r(G)`
(`moranExtinctionProb`). Population structure can make `ℓ_r(G)` small, but not too small:
* every strongly connected loopless digraph has `ℓ_r(G) > 1 / (5 r √n)`;
* every connected simple graph has `ℓ_r(G) > 1 / (42 r^{4/3} n^{1/3})`, and
  `ℓ_r(G) ≥ n / (288 r² m)` if it has `m` edges
(`moranExtinctionProb_lower_bounds`).

## Main definitions

* `extinctionProbFrom P S`: the limit of the probability `Pⁿ(S, ∅)` of extinction within `n`
  steps.
* `moranExtinctionProb adj r`: the extinction probability `ℓ_r(G)` from one uniformly placed
  mutant.

## Main results

* `moranExtinctionProb_lower_bounds`: the three lower bounds.
* `tendsto_moranExtinctionProb_top_and_starGraph`: `ℓ_r → 1/r` on large cliques and `ℓ_r → 1/r²`
  on large stars.

## Implementation notes

* The proofs follow Section 5 of Goldberg, Lapinskas, Lengler, Meier, Panagiotou and Pfister.
  The danger `Q_v = ∑_{u → v} 1 / d⁺(u)` of a vertex is the rate at which a lone mutant at `v` is
  overwritten. The first step from one mutant gives `ℓ({v}) ≥ Q_v / (r + Q_v)` (Observation 33),
  the first event from two mutants bounds `ℓ({u, v})` below (Lemma 34), and together they bound
  the total danger of the vertices of low extinction probability (Lemmas 35 and 36). The rest is
  the counting of the source: dyadic classes of danger (Lemma 37, for Theorem 7) and of degree
  (Theorem 3).
* The first-step identities come from main's absorption probabilities: `extinctionProbFrom` is
  harmonic, `1` at `∅` and `0` at the full set, so no almost-sure absorption is needed.
* The source does not say whether a digraph may have loops (§1 and Definition 12 of
  arXiv:1611.04209v4). Its Observation 33 fails at a vertex with a loop, whose danger would count
  the loop, so the digraphs here are loopless, as are simple graphs.
* On a simple graph without isolated vertices, `extinctionProbFrom` agrees with main's
  `MoranPhaseTransition.extinctionProbFrom` (`extinctionProbFrom_eq_moranPhaseTransition`). On a
  connected graph, `ℓ_r(G)` is then one minus main's `BirthDeathMoran.fixationProb`, which gives the
  limits on cliques and stars from main's `StarGraphMoran.fixationProb_starGraph`.
* Undocumented public parts: the unit arc weights `adjWeight`, used by `moranExtinctionProb`, and
  `extinctionProbFrom_eq_moranPhaseTransition`.

## References

* L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
  *Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758
  (2019) 73–93, arXiv:1611.04209v4, Section 5.
-/

@[expose] public section

namespace Domains.Biology.Ecology.MoranAmplifierBounds

open Finset Filter Topology
open Domains.Biology.Ecology.BdDbMoran
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace fitness_pos)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The model -/

section Model

variable (adj : V → V → Prop) [DecidableRel adj]

-- The unit weights of the arcs of the digraph `adj`.
def adjWeight : Matrix V V ℝ := fun u v => if adj u v then 1 else 0

/-- **Extinction probability from a mutant set.** For a real matrix $P$ indexed by the mutant sets
of the finite vertex set $V$, `extinctionProbFrom P S` is the limit as $n \to \infty$ of the entry
$P^n(S, \emptyset)$ of the $n$-th power of $P$ at the state $\emptyset$ with no mutant, with an
unspecified value where the limit does not exist. When $P$ is a stochastic matrix and $\emptyset$
is absorbing ($P(\emptyset, \emptyset) = 1$), $P^n(S, \emptyset)$ is the probability that the
process started from $S$ has gone extinct within $n$ steps, and the limit is the probability that
it ever goes extinct.

Source: introduced here, for the extinction probability $\ell_r(U)$ from a set $U$ of mutants of
L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister, *Asymptotically
optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019) 73–93,
numbering of arXiv:1611.04209v4 (the version read), §2, which is defined there for the Moran
process on a strongly connected digraph. -/
noncomputable def extinctionProbFrom (P : Matrix (Finset V) (Finset V) ℝ) (S : Finset V) : ℝ :=
  limUnder atTop fun n => (P ^ n) S ∅

/-- **Extinction probability of the Moran process on a digraph.** Let `adj` be the arc relation
of a digraph $G$ on the finite vertex set $V$ with $n$ vertices, and $P$ the matrix
`Domains.Biology.Ecology.BdDbMoran.bdMatrix` of the unit arc weights with mutant fitness $r$: in
one step a vertex is chosen with weight proportional to its fitness, $r$ for a mutant and $1$ for
a non-mutant, and its type is copied onto a uniformly random out-neighbour. Then
`moranExtinctionProb adj r` is the average over the vertices $v$ of `extinctionProbFrom P {v}`,
the sum of these $n$ values divided by $n$, which is $0$ when $V$ is empty, with $x/0$ read as
$0$. When $r > 0$ and every vertex has an out-neighbour, this is the probability $\ell_r(G)$ that
the process started from one mutant at a uniformly random vertex reaches the state with no
mutant.

Source: introduced here, for the extinction probability $\ell_r(G) = \frac{1}{n} \sum_v \ell_r(v)$
of L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), §1 and §2, which is defined there for
strongly connected digraphs and $r > 0$. -/
noncomputable def moranExtinctionProb (r : ℝ) : ℝ :=
  (∑ v, extinctionProbFrom (bdMatrix (adjWeight adj) r) {v}) / Fintype.card V

-- The out-degree of `u`.
private def outDeg (u : V) : ℕ := (univ.filter (adj u)).card

-- The danger `Q_v = ∑_{u → v} 1 / d⁺(u)` of `v`.
private noncomputable def danger (v : V) : ℝ :=
  ∑ u ∈ univ.filter (fun u => adj u v), 1 / (outDeg adj u : ℝ)

end Model

section Process

variable {adj : V → V → Prop} [DecidableRel adj] {r : ℝ}

omit [DecidableEq V] in
private theorem card_filter_adj (u : V) : (univ.filter (adj u)).card = outDeg adj u := rfl

omit [DecidableEq V] in
private theorem sum_adjWeight (u : V) : ∑ l, adjWeight adj u l = outDeg adj u := by
  simp [adjWeight, outDeg, sum_boole]

omit [DecidableEq V] in
private theorem outDeg_pos (hout : ∀ u, ∃ v, adj u v) (u : V) : 0 < outDeg adj u := by
  obtain ⟨v, hv⟩ := hout u
  exact card_pos.2 ⟨v, by simp [hv]⟩

omit [DecidableEq V] in
private theorem danger_nonneg (v : V) : 0 ≤ danger adj v :=
  sum_nonneg fun u _ => by positivity

/-- **Birth-death reproduction weight on a digraph with unit arc weights.**
Let `adj` be a decidable arc relation on a finite vertex set, `r` a real mutant fitness and `S`
the mutant set. The weight of an ordered pair `(u, v)` is zero if `u` has no arc to `v`.
Otherwise it is `f(u) / (F * d)`, where `f(u)` is `r` on `S` and one elsewhere, `F` is total
fitness, and `d` is the number of out-neighbours of `u`. Division by zero gives zero. For
positive `r` and positive out-degree at every vertex these are the one-step pair probabilities.

Sources: Galanis, Göbel, Goldberg, Lapinskas and Richerby, *Amplifiers for the Moran Process*,
arXiv:1512.05632v2, §1 (fitness-proportional birth and a uniform out-neighbour). -/
theorem bdWeight_adjWeight (S : Finset V) (u v : V) :
    bdWeight (adjWeight adj) r S u v = if adj u v then
      fitness r S u / ((∑ w, fitness r S w) * (univ.filter (adj u)).card) else 0 := by
  simp only [bdWeight, sum_adjWeight, outDeg]
  by_cases h : adj u v
  · simp only [adjWeight, h, ite_true]
    field_simp
  · simp [adjWeight, h]

variable [Nonempty V]

private theorem totalFitness_pos (hr : 0 < r) (S : Finset V) : 0 < ∑ w, fitness r S w :=
  sum_pos (fun w _ => fitness_pos hr S w) univ_nonempty

private theorem rowStochastic (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) :
    bdMatrix (adjWeight adj) r ∈ Matrix.rowStochastic ℝ (Finset V) :=
  bdMatrix_mem_rowStochastic (fun i j => by unfold adjWeight; split_ifs <;> norm_num) hr
    fun i => by rw [sum_adjWeight]; exact_mod_cast outDeg_pos hout i

private theorem sum_weights (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) (S : Finset V) :
    ∑ u, ∑ v, bdWeight (adjWeight adj) r S u v = 1 :=
  sum_bdWeight hr (fun i => by rw [sum_adjWeight]; exact_mod_cast outDeg_pos hout i) S

private theorem empty_absorbing (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) :
    bdMatrix (adjWeight adj) r ∅ ∅ = 1 :=
  replacementMatrix_empty_empty (sum_weights hout hr)

private theorem univ_absorbing (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) :
    bdMatrix (adjWeight adj) r univ univ = 1 :=
  replacementMatrix_univ_univ (sum_weights hout hr)

private theorem extinction_nonneg (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) (S : Finset V) :
    0 ≤ extinctionProbFrom (bdMatrix (adjWeight adj) r) S :=
  Matrix.limUnder_pow_apply_nonneg (rowStochastic hout hr) (empty_absorbing hout hr) S

private theorem extinction_le_one (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) (S : Finset V) :
    extinctionProbFrom (bdMatrix (adjWeight adj) r) S ≤ 1 :=
  Matrix.limUnder_pow_apply_le_one (rowStochastic hout hr) (empty_absorbing hout hr) S

private theorem extinction_empty (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) :
    extinctionProbFrom (bdMatrix (adjWeight adj) r) ∅ = 1 :=
  Matrix.limUnder_pow_apply_self_of_absorbing (rowStochastic hout hr) (empty_absorbing hout hr)

-- The first-step identity, as a sum of changes.
private theorem sum_weight_mul_sub (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) (S : Finset V) :
    ∑ u, ∑ v, bdWeight (adjWeight adj) r S u v *
      (extinctionProbFrom (bdMatrix (adjWeight adj) r) (replace S u v) -
        extinctionProbFrom (bdMatrix (adjWeight adj) r) S) = 0 := by
  have h := Matrix.limUnder_pow_apply_eq_sum_of_absorbing (rowStochastic hout hr)
    (empty_absorbing hout hr) S
  have h' : extinctionProbFrom (bdMatrix (adjWeight adj) r) S =
      ∑ u, ∑ v, bdWeight (adjWeight adj) r S u v *
        extinctionProbFrom (bdMatrix (adjWeight adj) r) (replace S u v) := by
    rw [extinctionProbFrom, h]
    exact sum_replacementMatrix_mul _ S _
  have hs := sum_weights hout hr S
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
  linarith

-- The weights of the pairs from a fixed parent.
private theorem sum_weight_left (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) (S : Finset V) (u : V) :
    ∑ v, bdWeight (adjWeight adj) r S u v = fitness r S u / ∑ w, fitness r S w := by
  have hd : (0 : ℝ) < outDeg adj u := by exact_mod_cast outDeg_pos hout u
  have hT := totalFitness_pos hr S
  simp only [bdWeight_adjWeight, card_filter_adj (adj := adj)]
  rw [← sum_filter, sum_const]
  simp only [nsmul_eq_mul]
  change (outDeg adj u : ℝ) * _ = _
  field_simp

end Process

/-! ### The first steps from one and two mutants -/

section FirstSteps

variable {adj : V → V → Prop} [DecidableRel adj] {r : ℝ} [Nonempty V]

-- The extinction probability from `S` on the digraph `adj`.
private noncomputable abbrev ell (adj : V → V → Prop) [DecidableRel adj] (r : ℝ) (S : Finset V) :
    ℝ :=
  extinctionProbFrom (bdMatrix (adjWeight adj) r) S

private theorem ell_empty (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) : ell adj r ∅ = 1 :=
  extinction_empty hout hr

omit [Fintype V] [Nonempty V] in
private theorem fitness_singleton_self (u : V) : fitness r {u} u = r := by simp [fitness]

omit [Fintype V] [Nonempty V] in
private theorem fitness_singleton_ne {u a : V} (h : a ≠ u) : fitness r {u} a = 1 := by
  simp [fitness, h]

-- The identity of the first step from one mutant.
private theorem singleton_identity (hirr : ∀ v, ¬ adj v v) (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r)
    (u : V) :
    r * ((∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})) / outDeg adj u) -
      r * ell adj r {u} + danger adj u * (1 - ell adj r {u}) = 0 := by
  set T := ∑ w, fitness r {u} w with hT
  have hT0 : 0 < T := totalFitness_pos hr {u}
  have hd : (0 : ℝ) < outDeg adj u := by exact_mod_cast outDeg_pos hout u
  have h := sum_weight_mul_sub hout hr {u}
  rw [← add_sum_erase _ _ (mem_univ u)] at h
  -- the parent `u`
  have h1 : ∑ b, bdWeight (adjWeight adj) r {u} u b *
      (ell adj r (replace {u} u b) - ell adj r {u}) =
      (r / T) * ((∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})) / outDeg adj u) -
        (r / T) * ell adj r {u} := by
    have hrep : ∀ b, replace {u} u b = insert b {u} := fun b => by simp [replace]
    simp only [hrep, mul_sub, sum_sub_distrib, ← sum_mul, sum_weight_left hout hr,
      fitness_singleton_self]
    congr 1
    simp only [bdWeight_adjWeight, card_filter_adj (adj := adj), fitness_singleton_self,
      ite_mul, zero_mul]
    rw [← sum_filter, ← hT]
    simp only [div_eq_mul_inv, mul_sum, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  -- the other parents
  have h2 : ∀ a ∈ univ.erase u, ∑ b, bdWeight (adjWeight adj) r {u} a b *
      (ell adj r (replace {u} a b) - ell adj r {u}) =
      (if adj a u then 1 / (T * outDeg adj a) else 0) * (1 - ell adj r {u}) := by
    intro a ha
    have hau : a ≠ u := (mem_erase.1 ha).1
    have hrep : ∀ b, replace {u} a b = if b = u then ∅ else {u} := fun b => by
      by_cases hb : b = u
      · subst hb
        simp [replace, hau]
      · simp [replace, hau, hb, Finset.erase_eq_of_notMem]
    simp only [hrep]
    rw [sum_eq_single u (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ u) h)]
    simp only [↓reduceIte, bdWeight_adjWeight, card_filter_adj (adj := adj),
      fitness_singleton_ne hau, ell_empty hout hr]
    rw [← hT]
  rw [h1, sum_congr rfl h2] at h
  have h3 : ∑ a ∈ univ.erase u, (if adj a u then 1 / (T * outDeg adj a) else 0) =
      danger adj u / T := by
    rw [danger, sum_div, ← sum_filter]
    have hs : (univ.erase u).filter (fun a => adj a u) = univ.filter (fun a => adj a u) := by
      ext a
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun hau => by subst hau; exact hirr _ h, h⟩
    rw [hs]
    exact sum_congr rfl fun a _ => by ring
  rw [← sum_mul, h3] at h
  have hfin : T * ((r / T) * ((∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})) /
      outDeg adj u) - (r / T) * ell adj r {u} + danger adj u / T * (1 - ell adj r {u})) = 0 := by
    rw [h, mul_zero]
  have e : T * ((r / T) * ((∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})) /
      outDeg adj u) - (r / T) * ell adj r {u} + danger adj u / T * (1 - ell adj r {u})) =
      r * ((∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})) / outDeg adj u) -
        r * ell adj r {u} + danger adj u * (1 - ell adj r {u}) := by
    field_simp
  rw [← e]
  exact hfin

/-- Observation 33. -/
private theorem danger_div_le_ell (hirr : ∀ v, ¬ adj v v) (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r)
    (u : V) : danger adj u / (r + danger adj u) ≤ ell adj r {u} := by
  have h := singleton_identity hirr hout hr u
  have hQ := danger_nonneg (adj := adj) u
  have hS : 0 ≤ (∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})) / outDeg adj u :=
    div_nonneg (sum_nonneg fun b _ => extinction_nonneg hout hr _) (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hr.le hS]

-- The weight of a pair whose parent is a non-mutant.
omit [Nonempty V] in
private theorem weight_of_not_mem {S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    bdWeight (adjWeight adj) r S a b =
      if adj a b then 1 / ((∑ w, fitness r S w) * outDeg adj a) else 0 := by
  rw [bdWeight_adjWeight, card_filter_adj (adj := adj)]
  simp [fitness, ha]

-- The first event from two mutants (the proof of Lemma 34): with `S = {u, v}` and
-- `Q̄_x = ∑_{a ∉ S, a → x} 1 / d⁺(a)`, `ℓ(S) (2r + Q̄_u + Q̄_v) ≥ Q̄_v ℓ({u})`.
private theorem pair_bound (hirr : ∀ v, ¬ adj v v) (hout : ∀ u, ∃ v, adj u v) (hr : 0 < r) {u v : V}
    (huv : adj u v) :
    (∑ a ∈ univ.filter (fun a => a ∉ ({v, u} : Finset V) ∧ adj a v), 1 / (outDeg adj a : ℝ)) *
        ell adj r {u} ≤
      ell adj r {v, u} * (2 * r +
        ∑ a ∈ univ.filter (fun a => a ∉ ({v, u} : Finset V) ∧ adj a u), 1 / (outDeg adj a : ℝ) +
        ∑ a ∈ univ.filter (fun a => a ∉ ({v, u} : Finset V) ∧ adj a v),
          1 / (outDeg adj a : ℝ)) := by
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  set S : Finset V := {v, u} with hS
  set T := ∑ w, fitness r S w with hT
  have hT0 : 0 < T := totalFitness_pos hr S
  set Qu := ∑ a ∈ univ.filter (fun a => a ∉ S ∧ adj a u), 1 / (outDeg adj a : ℝ)
  set Qv := ∑ a ∈ univ.filter (fun a => a ∉ S ∧ adj a v), 1 / (outDeg adj a : ℝ)
  set L := ell adj r S
  set Lu := ell adj r {u}
  have hL0 : 0 ≤ L := extinction_nonneg hout hr S
  have h := sum_weight_mul_sub hout hr S
  -- a lower bound for every pair
  set g : V → V → ℝ := fun a b =>
    if a ∈ S then -(bdWeight (adjWeight adj) r S a b * L)
    else if b = v then bdWeight (adjWeight adj) r S a b * (Lu - L)
    else if b = u then -(bdWeight (adjWeight adj) r S a b * L) else 0 with hg
  have hle : ∀ a b, g a b ≤ bdWeight (adjWeight adj) r S a b *
      (ell adj r (replace S a b) - L) := by
    intro a b
    have hp := bdWeight_nonneg (W := adjWeight adj) (fun i j => by
      unfold adjWeight; split_ifs <;> norm_num) hr S a b
    simp only [hg]
    by_cases ha : a ∈ S
    · simp only [ha, ite_true, replace]
      nlinarith [extinction_nonneg hout hr (insert b S)]
    · simp only [ha, ite_false, replace]
      by_cases hbv : b = v
      · subst hbv
        have : S.erase b = {u} := by
          rw [hS]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h1, h2 | h2⟩
            · exact absurd h2 h1
            · exact h2
          · rintro rfl; exact ⟨hne, Or.inr rfl⟩
        simp only [↓reduceIte, this]
        exact le_rfl
      · simp only [hbv, ↓reduceIte]
        by_cases hbu : b = u
        · subst hbu
          simp only [↓reduceIte]
          nlinarith [extinction_nonneg hout hr (S.erase b)]
        · simp only [hbu, ↓reduceIte]
          have hb : b ∉ S := by simp [hS, hbv, hbu]
          rw [Finset.erase_eq_of_notMem hb, sub_self, mul_zero]
  have hsum : ∑ a, ∑ b, g a b ≤ 0 := by
    rw [← h]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => hle a b
  -- evaluating the lower bound
  have hrow : ∀ a, ∑ b, g a b = if a ∈ S then -(fitness r S a / T * L)
      else bdWeight (adjWeight adj) r S a v * (Lu - L) -
        bdWeight (adjWeight adj) r S a u * L := by
    intro a
    by_cases ha : a ∈ S
    · simp only [hg, ha, ite_true]
      rw [sum_neg_distrib, ← sum_mul, sum_weight_left hout hr]
    · simp only [hg, ha, ite_false]
      have hsplit : ∀ b, (if b = v then bdWeight (adjWeight adj) r S a b * (Lu - L)
          else if b = u then -(bdWeight (adjWeight adj) r S a b * L) else 0) =
          (if b = v then bdWeight (adjWeight adj) r S a v * (Lu - L) else 0) +
            (if b = u then -(bdWeight (adjWeight adj) r S a u * L) else 0) := by
        intro b
        by_cases hbv : b = v
        · subst hbv; simp [Ne.symm hne]
        · by_cases hbu : b = u
          · subst hbu; simp [hbv]
          · simp [hbv, hbu]
      simp only [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      ring
  simp only [hrow] at hsum
  rw [sum_ite] at hsum
  have hin : ∑ a ∈ univ.filter (fun a => a ∈ S), -(fitness r S a / T * L) = -(2 * r / T * L) := by
    have hf : univ.filter (fun a => a ∈ S) = S := by ext; simp
    rw [hf, sum_neg_distrib, ← sum_mul, ← sum_div]
    have : ∑ a ∈ S, fitness r S a = 2 * r := by
      rw [sum_congr rfl fun a ha => (show fitness r S a = r by simp [fitness, ha]), sum_const,
        hS, card_insert_of_notMem (by simp [Ne.symm hne]), card_singleton]
      norm_num
    rw [this]
  have hout' : ∀ x, ∑ a ∈ univ.filter (fun a => a ∉ S), bdWeight (adjWeight adj) r S a x =
      (∑ a ∈ univ.filter (fun a => a ∉ S ∧ adj a x), 1 / (outDeg adj a : ℝ)) / T := by
    intro x
    rw [sum_congr rfl fun a ha => weight_of_not_mem (mem_filter.1 ha).2 x, ← sum_filter,
      filter_filter, sum_div]
    exact sum_congr rfl fun a _ => by rw [← hT]; ring
  have hnot : ∑ a ∈ univ.filter (fun a => a ∉ S), (bdWeight (adjWeight adj) r S a v * (Lu - L) -
      bdWeight (adjWeight adj) r S a u * L) = Qv / T * (Lu - L) - Qu / T * L := by
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hout', hout']
  rw [hin, hnot] at hsum
  have key : T * (-(2 * r / T * L) + (Qv / T * (Lu - L) - Qu / T * L)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hT0.le hsum
  have e : T * (-(2 * r / T * L) + (Qv / T * (Lu - L) - Qu / T * L)) =
      Qv * Lu - L * (2 * r + Qu + Qv) := by
    field_simp
    ring
  rw [e] at key
  linarith

-- Lemma 34: if `ℓ({u}) ≤ 1/2` and `u → v`, then `ℓ({u, v}) ≥ (1 - 3r / (2r + Q_v)) ℓ({u})`.
private theorem ell_pair_ge (hirr : ∀ v, ¬ adj v v) (hout : ∀ u, ∃ v, adj u v) (hr : 1 ≤ r)
    {u v : V}
    (huv : adj u v) (hu : ell adj r {u} ≤ 1 / 2) :
    (1 - 3 * r / (2 * r + danger adj v)) * ell adj r {u} ≤ ell adj r {v, u} := by
  have hr0 : 0 < r := by linarith
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have hb := pair_bound hirr hout hr0 huv
  set S : Finset V := {v, u} with hS
  set Qu := ∑ a ∈ univ.filter (fun a => a ∉ S ∧ adj a u), 1 / (outDeg adj a : ℝ)
  set Qv := ∑ a ∈ univ.filter (fun a => a ∉ S ∧ adj a v), 1 / (outDeg adj a : ℝ)
  have hLu0 : 0 ≤ ell adj r {u} := extinction_nonneg hout hr0 {u}
  have hL0 : 0 ≤ ell adj r S := extinction_nonneg hout hr0 S
  -- `Q̄_u ≤ Q_u ≤ r`
  have hQu : Qu ≤ r := by
    have h1 : Qu ≤ danger adj u :=
      sum_le_sum_of_subset_of_nonneg (fun a ha => by simp only [mem_filter] at ha ⊢; exact
        ⟨mem_univ _, ha.2.2⟩) fun a _ _ => by positivity
    have h2 := danger_div_le_ell hirr hout hr0 u
    have hQ := danger_nonneg (adj := adj) u
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith
  -- `Q̄_v ≥ Q_v - 1 ≥ Q_v - r`
  have hQv : danger adj v - r ≤ Qv := by
    have hsplit := sum_filter_add_sum_filter_not (univ.filter (fun a => adj a v))
      (fun a => a ∈ S) (fun a => 1 / (outDeg adj a : ℝ))
    have hin : (univ.filter (fun a => adj a v)).filter (fun a => a ∈ S) = {u} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hS, mem_insert]
      constructor
      · rintro ⟨h1, rfl | rfl⟩
        · exact absurd h1 (hirr _)
        · rfl
      · rintro rfl; exact ⟨huv, Or.inr rfl⟩
    have hnot : (univ.filter (fun a => adj a v)).filter (fun a => a ∉ S) =
        univ.filter (fun a => a ∉ S ∧ adj a v) := by
      ext a; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [hin, hnot, sum_singleton] at hsplit
    have hd : (1 : ℝ) ≤ outDeg adj u := by exact_mod_cast outDeg_pos hout u
    have : 1 / (outDeg adj u : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
    rw [danger]
    linarith
  have hQv0 : 0 ≤ Qv := sum_nonneg fun a _ => by positivity
  have hdv := danger_nonneg (adj := adj) v
  have key : Qv * ell adj r {u} ≤ ell adj r S * (3 * r + Qv) := by
    calc Qv * ell adj r {u} ≤ ell adj r S * (2 * r + Qu + Qv) := hb
      _ ≤ ell adj r S * (3 * r + Qv) := by nlinarith
  have hpos : 0 < 2 * r + danger adj v := by linarith
  have hpos' : 0 < 3 * r + Qv := by linarith
  calc (1 - 3 * r / (2 * r + danger adj v)) * ell adj r {u}
      ≤ (1 - 3 * r / (3 * r + Qv)) * ell adj r {u} := by
        refine mul_le_mul_of_nonneg_right ?_ hLu0
        have : 3 * r / (3 * r + Qv) ≤ 3 * r / (2 * r + danger adj v) :=
          div_le_div_of_nonneg_left (by linarith) hpos (by linarith)
        linarith
    _ = Qv * ell adj r {u} / (3 * r + Qv) := by field_simp; ring
    _ ≤ ell adj r S := by rw [div_le_iff₀ hpos']; exact key

-- Lemma 35: if `ℓ({u}) ≤ 1/4`, then `Q_u ≤ (4 r ℓ({u}) / d⁺(u)) ∑_{u → v} r / (2r + Q_v)`.
private theorem danger_le_of_ell_le (hirr : ∀ v, ¬ adj v v) (hout : ∀ u, ∃ v, adj u v) (hr : 1 ≤ r)
    {u : V} (hu : ell adj r {u} ≤ 1 / 4) :
    danger adj u ≤ 4 * r * ell adj r {u} / outDeg adj u *
      ∑ v ∈ univ.filter (adj u), r / (2 * r + danger adj v) := by
  have hr0 : 0 < r := by linarith
  have hd : (0 : ℝ) < outDeg adj u := by exact_mod_cast outDeg_pos hout u
  have hid := singleton_identity hirr hout hr0 u
  have hLu0 : 0 ≤ ell adj r {u} := extinction_nonneg hout hr0 {u}
  have hpair : ∀ b ∈ univ.filter (adj u), (1 - 3 * r / (2 * r + danger adj b)) * ell adj r {u} ≤
      ell adj r (insert b {u}) := fun b hb =>
    ell_pair_ge hirr hout hr (mem_filter.1 hb).2 (by linarith)
  have hsum := sum_le_sum hpair
  rw [← sum_mul, sum_sub_distrib, sum_const] at hsum
  simp only [nsmul_eq_mul, mul_one] at hsum
  change ((outDeg adj u : ℝ) - _) * _ ≤ _ at hsum
  set X := ∑ b ∈ univ.filter (adj u), r / (2 * r + danger adj b)
  have hX : ∑ b ∈ univ.filter (adj u), 3 * r / (2 * r + danger adj b) = 3 * X := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [hX] at hsum
  have hX0 : 0 ≤ X := sum_nonneg fun b _ => div_nonneg hr0.le (by
    have := danger_nonneg (adj := adj) b; linarith)
  have hQ := danger_nonneg (adj := adj) u
  set SS := ∑ b ∈ univ.filter (adj u), ell adj r (insert b {u})
  -- from the identity: `Q_u (1 - ℓ) = r ℓ - r SS / d ≤ 3 r ℓ X / d`
  have h1 : danger adj u * (1 - ell adj r {u}) ≤ 3 * (r * ell adj r {u} / outDeg adj u) * X := by
    have e : danger adj u * (1 - ell adj r {u}) = r * ell adj r {u} - r * (SS / outDeg adj u) := by
      linarith
    rw [e]
    have : r * (((outDeg adj u : ℝ) - 3 * X) * ell adj r {u}) / outDeg adj u ≤ r * SS /
        outDeg adj u := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact mul_le_mul_of_nonneg_left hsum hr0.le
    have e2 : r * (((outDeg adj u : ℝ) - 3 * X) * ell adj r {u}) / outDeg adj u =
        r * ell adj r {u} - 3 * (r * ell adj r {u} / outDeg adj u) * X := by
      field_simp
    have e4 : r * SS / (outDeg adj u : ℝ) = r * (SS / outDeg adj u) := mul_div_assoc _ _ _
    rw [e2, e4] at this
    linarith
  have h2 : 0 ≤ 3 * (r * ell adj r {u} / outDeg adj u) * X := by positivity
  have h3 : danger adj u * (3 / 4) ≤ danger adj u * (1 - ell adj r {u}) :=
    mul_le_mul_of_nonneg_left (by linarith) hQ
  have e3 : 4 * r * ell adj r {u} / outDeg adj u * X =
      4 / 3 * (3 * (r * ell adj r {u} / outDeg adj u) * X) := by ring
  rw [e3]
  linarith

-- Lemma 36: if every vertex of `A` has `ℓ({v}) ≤ α ≤ 1/4`, then
-- `∑_{v ∈ A} Q_v ≤ 4 r² α ∑_{w ∈ N⁺(A)} ℓ({w})`.
private theorem sum_danger_le (hirr : ∀ v, ¬ adj v v) (hout : ∀ u, ∃ v, adj u v) (hr : 1 ≤ r)
    (A : Finset V) {α : ℝ} (hα : α ≤ 1 / 4) (hA : ∀ v ∈ A, ell adj r {v} ≤ α) :
    ∑ v ∈ A, danger adj v ≤
      4 * r ^ 2 * α * ∑ w ∈ univ.filter (fun w => ∃ v ∈ A, adj v w), ell adj r {w} := by
  have hr0 : 0 < r := by linarith
  have hQpos : ∀ w, 0 < 2 * r + danger adj w := fun w => by
    have := danger_nonneg (adj := adj) w; linarith
  -- each vertex of `A`
  have h1 : ∀ v ∈ A, danger adj v ≤ 4 * r ^ 2 * α *
      ∑ w, if adj v w then 1 / (outDeg adj v : ℝ) * (1 / (2 * r + danger adj w)) else 0 := by
    intro v hv
    have hd : (0 : ℝ) < outDeg adj v := by exact_mod_cast outDeg_pos hout v
    refine (danger_le_of_ell_le hirr hout hr ((hA v hv).trans hα)).trans ?_
    have hX0 : 0 ≤ ∑ w ∈ univ.filter (adj v), r / (2 * r + danger adj w) :=
      sum_nonneg fun w _ => div_nonneg hr0.le (hQpos w).le
    calc 4 * r * ell adj r {v} / outDeg adj v * ∑ w ∈ univ.filter (adj v), r / (2 * r +
          danger adj w)
        ≤ 4 * r * α / outDeg adj v * ∑ w ∈ univ.filter (adj v), r / (2 * r + danger adj w) := by
          gcongr
          exact hA v hv
      _ = 4 * r ^ 2 * α * ∑ w, if adj v w then 1 / (outDeg adj v : ℝ) *
            (1 / (2 * r + danger adj w)) else 0 := by
          rw [← sum_filter, mul_sum, mul_sum]
          exact sum_congr rfl fun w _ => by field_simp
  rcases A.eq_empty_or_nonempty with hAe | ⟨v₀, hv₀⟩
  · subst hAe
    simp
  have hα0 : 0 ≤ α := (extinction_nonneg hout hr0 _).trans (hA v₀ hv₀)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw : ∀ w, ∑ v ∈ A, (if adj v w then 1 / (outDeg adj v : ℝ) *
      (1 / (2 * r + danger adj w)) else 0) ≤ if (∃ v ∈ A, adj v w) then ell adj r {w} else 0 := by
    intro w
    have hQw := danger_nonneg (adj := adj) w
    split_ifs with hN
    · calc ∑ v ∈ A, (if adj v w then 1 / (outDeg adj v : ℝ) * (1 / (2 * r + danger adj w))
            else 0)
          = (∑ v ∈ A.filter (fun v => adj v w), 1 / (outDeg adj v : ℝ)) *
              (1 / (2 * r + danger adj w)) := by
            rw [sum_filter, sum_mul]
            exact sum_congr rfl fun v _ => by split_ifs <;> simp
        _ ≤ danger adj w * (1 / (2 * r + danger adj w)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by have := hQpos w; positivity)
            exact sum_le_sum_of_subset_of_nonneg (fun v hv => by
              simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.2)
              fun v _ _ => by positivity
        _ ≤ danger adj w / (r + danger adj w) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left hQw (by linarith) (by linarith)
        _ ≤ ell adj r {w} := danger_div_le_ell hirr hout hr0 w
    · refine le_of_eq (sum_eq_zero fun v hv => ?_)
      simp only [show ¬ adj v w from fun h => hN ⟨v, hv, h⟩, ↓reduceIte]
  calc ∑ w, ∑ v ∈ A, (if adj v w then 1 / (outDeg adj v : ℝ) * (1 / (2 * r + danger adj w))
        else 0)
      ≤ ∑ w, (if (∃ v ∈ A, adj v w) then ell adj r {w} else 0) := sum_le_sum fun w _ => hw w
    _ = ∑ w ∈ univ.filter (fun w => ∃ v ∈ A, adj v w), ell adj r {w} := (sum_filter _ _).symm

end FirstSteps

/-! ### Digraphs -/

section Digraph

variable {adj : V → V → Prop} [DecidableRel adj] {r : ℝ}

omit [DecidableEq V] [DecidableRel adj] in
private theorem exists_adj_of_reflTransGen (hsc : ∀ u v, Relation.ReflTransGen adj u v)
    (hn : 2 ≤ Fintype.card V) (u : V) : ∃ v, adj u v := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w ≠ u := by
    by_contra h
    push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    omega
  rcases (hsc u w).cases_head with h | ⟨c, hc, _⟩
  · exact absurd h.symm hw
  · exact ⟨c, hc⟩

omit [DecidableEq V] [DecidableRel adj] in
private theorem exists_adj_to_of_reflTransGen (hsc : ∀ u v, Relation.ReflTransGen adj u v)
    (hn : 2 ≤ Fintype.card V) (v : V) : ∃ u, adj u v := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra h
    push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    omega
  rcases (hsc w v).cases_tail with h | ⟨c, _, hc⟩
  · exact absurd h.symm hw
  · exact ⟨c, hc⟩

omit [DecidableEq V] in
private theorem outDeg_le_card (u : V) : outDeg adj u ≤ Fintype.card V :=
  (card_le_univ _).trans le_rfl

-- In a strongly connected digraph every vertex has danger at least `1/n`.
omit [DecidableEq V] in
private theorem one_div_card_le_danger (hsc : ∀ u v, Relation.ReflTransGen adj u v)
    (hn : 2 ≤ Fintype.card V) (v : V) : 1 / (Fintype.card V : ℝ) ≤ danger adj v := by
  classical
  obtain ⟨u, hu⟩ := exists_adj_to_of_reflTransGen hsc hn v
  have hd : (0 : ℝ) < outDeg adj u := by
    exact_mod_cast outDeg_pos (exists_adj_of_reflTransGen hsc hn) u
  have hle : (outDeg adj u : ℝ) ≤ Fintype.card V := by exact_mod_cast outDeg_le_card u
  calc 1 / (Fintype.card V : ℝ) ≤ 1 / (outDeg adj u : ℝ) := one_div_le_one_div_of_le hd hle
    _ ≤ danger adj v := single_le_sum (f := fun u => 1 / (outDeg adj u : ℝ))
        (fun _ _ => by positivity) (by simp [hu])

-- Theorem 1.
private theorem one_div_lt_moranExtinctionProb_of_digraph (hirr : ∀ v, ¬ adj v v)
    (hsc : ∀ u v, Relation.ReflTransGen adj u v) (hn : 2 ≤ Fintype.card V) (hr : 1 < r) :
    1 / (5 * r * Real.sqrt (Fintype.card V)) < moranExtinctionProb adj r := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hout := exists_adj_of_reflTransGen hsc hn
  have hr0 : 0 < r := by linarith
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  have hn2 : (2 : ℝ) ≤ n := by rw [hn']; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  set L := moranExtinctionProb adj r with hL
  have hsumL : ∑ v, ell adj r {v} = n * L := by
    rw [hL, moranExtinctionProb, hn']
    field_simp
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsqrt0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  -- every vertex has `ℓ({v}) ≥ Q_v / (r + Q_v) ≥ 1 / (r n + 1)`
  have hlow : ∀ v, 1 / (r * n + 1) ≤ ell adj r {v} := by
    intro v
    have hQ := one_div_card_le_danger hsc hn v
    have h33 := danger_div_le_ell hirr hout hr0 v
    refine le_trans ?_ h33
    rw [div_le_div_iff₀ (by positivity) (by have := danger_nonneg (adj := adj) v; positivity)]
    rw [div_le_iff₀ hn0] at hQ
    nlinarith
  have hL0 : 0 < L := by
    have h1 : n * (1 / (r * n + 1)) ≤ n * L := by
      rw [← hsumL]
      calc n * (1 / (r * n + 1)) = ∑ _v : V, 1 / (r * n + 1) := by simp [hn']
        _ ≤ ∑ v, ell adj r {v} := sum_le_sum fun v _ => hlow v
    have h2 : 0 < 1 / (r * n + 1) := by positivity
    nlinarith
  rcases (show Fintype.card V = 2 ∨ 3 ≤ Fintype.card V by omega) with h2 | h3
  · -- two vertices: every vertex has danger at least `1`
    have hn2' : n = 2 := by rw [hn']; exact_mod_cast h2
    have hlow2 : ∀ v, 1 / (r + 1) ≤ ell adj r {v} := by
      intro v
      obtain ⟨u, hu⟩ := exists_adj_to_of_reflTransGen hsc hn v
      have huv : u ≠ v := fun h => hirr u (h ▸ hu)
      have hd1 : outDeg adj u ≤ 1 := by
        have hsub : univ.filter (adj u) ⊆ univ.erase u := fun w hw => by
          simp only [mem_filter, mem_univ, true_and] at hw
          exact mem_erase.2 ⟨fun h => hirr u (h ▸ hw), mem_univ w⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_univ u), card_univ, h2] at this
        exact this
      have hd0 : 0 < outDeg adj u := outDeg_pos hout u
      have hQ : 1 ≤ danger adj v := by
        have hdu : (outDeg adj u : ℝ) = 1 := by exact_mod_cast le_antisymm hd1 hd0
        calc (1 : ℝ) = 1 / (outDeg adj u : ℝ) := by rw [hdu]; norm_num
          _ ≤ danger adj v := single_le_sum (f := fun u => 1 / (outDeg adj u : ℝ))
              (fun _ _ => by positivity) (by simp [hu])
      refine le_trans ?_ (danger_div_le_ell hirr hout hr0 v)
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have hL2 : 1 / (r + 1) ≤ L := by
      have h1 : n * (1 / (r + 1)) ≤ n * L := by
        rw [← hsumL]
        calc n * (1 / (r + 1)) = ∑ _v : V, 1 / (r + 1) := by simp [hn']
          _ ≤ ∑ v, ell adj r {v} := sum_le_sum fun v _ => hlow2 v
      exact le_of_mul_le_mul_left h1 hn0
    refine lt_of_lt_of_le ?_ hL2
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 1 < Real.sqrt n := by
      rw [hn2', show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  · have hn3 : (3 : ℝ) ≤ n := by rw [hn']; exact_mod_cast h3
    have h58 : (8 : ℝ) / 5 < Real.sqrt n := by
      rw [show (8 : ℝ) / 5 = Real.sqrt ((8 / 5) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    by_cases hL8 : 1 / 8 ≤ L
    · refine lt_of_lt_of_le ?_ hL8
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    push Not at hL8
    -- the vertices of low extinction probability
    set A := univ.filter (fun v => ell adj r {v} ≤ 2 * L) with hA
    have hAcard : n < 2 * (A.card : ℝ) := by
      have hsplit := sum_filter_add_sum_filter_not univ (fun v => ell adj r {v} ≤ 2 * L)
        (fun v => ell adj r {v})
      rw [hsumL] at hsplit
      have hAc := card_filter_add_card_filter_not
        (s := (univ : Finset V)) (fun v => ell adj r {v} ≤ 2 * L)
      rw [card_univ] at hAc
      set B := univ.filter (fun v => ¬ ell adj r {v} ≤ 2 * L)
      have hAc' : (A.card : ℝ) + B.card = n := by rw [hn']; exact_mod_cast hAc
      rcases B.eq_empty_or_nonempty with hB | hB
      · rw [hB, card_empty, Nat.cast_zero, add_zero] at hAc'
        rw [hAc']
        linarith
      · have hBsum : 2 * L * B.card < ∑ v ∈ B, ell adj r {v} := by
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_lt_sum_of_nonempty hB fun v hv => by
            simp only [B, mem_filter, mem_univ, true_and] at hv
            push Not at hv
            exact hv
        have hAsum : 0 ≤ ∑ v ∈ A, ell adj r {v} := sum_nonneg fun v _ =>
          extinction_nonneg hout hr0 _
        have : 2 * L * B.card < n * L := by linarith
        have : 2 * (B.card : ℝ) < n := by nlinarith
        linarith
    -- Lemma 36 with `α = 2 ℓ`
    have h36 := sum_danger_le hirr hout hr.le A (α := 2 * L) (by linarith) fun v hv => by
      simp only [hA, mem_filter, mem_univ, true_and] at hv; exact hv
    have hN : ∑ w ∈ univ.filter (fun w => ∃ v ∈ A, adj v w), ell adj r {w} ≤ n * L := by
      rw [← hsumL]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        extinction_nonneg hout hr0 _
    have hQA : (A.card : ℝ) * (1 / n) ≤ ∑ v ∈ A, danger adj v := by
      have : ∑ _v ∈ A, 1 / n = (A.card : ℝ) * (1 / n) := by rw [sum_const, nsmul_eq_mul]
      rw [← this]
      exact sum_le_sum fun v _ => one_div_card_le_danger hsc hn v
    have hkey : 1 / 2 < 8 * r ^ 2 * n * L ^ 2 := by
      have h1 : (A.card : ℝ) * (1 / n) > 1 / 2 := by
        rw [gt_iff_lt, mul_one_div, lt_div_iff₀ hn0]
        linarith
      have h2 : 4 * r ^ 2 * (2 * L) * ∑ w ∈ univ.filter (fun w => ∃ v ∈ A, adj v w),
          ell adj r {w} ≤ 4 * r ^ 2 * (2 * L) * (n * L) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      nlinarith
    -- `1 < (4 r √n ℓ)²`
    have hx : 1 < 4 * r * Real.sqrt n * L := by
      have hsq' : (4 * r * Real.sqrt n * L) ^ 2 = 16 * r ^ 2 * n * L ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsq]; ring
      have h1 : (1 : ℝ) ^ 2 < (4 * r * Real.sqrt n * L) ^ 2 := by rw [hsq']; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

end Digraph

/-! ### Common steps -/

section Common

variable {adj : V → V → Prop} [DecidableRel adj] {r : ℝ}

omit [DecidableEq V] in
-- More than half of the vertices have at most twice the average.
private theorem lt_two_mul_card_filter [Nonempty V] {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) {L : ℝ}
    (hL : 0 < L) (hsum : ∑ v, f v = Fintype.card V * L) :
    (Fintype.card V : ℝ) < 2 * (univ.filter (fun v => f v ≤ 2 * L)).card := by
  set A := univ.filter (fun v => f v ≤ 2 * L)
  set B := univ.filter (fun v => ¬ f v ≤ 2 * L)
  have hsplit := sum_filter_add_sum_filter_not univ (fun v => f v ≤ 2 * L) f
  have hAc := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => f v ≤ 2 * L)
  rw [card_univ] at hAc
  have hAc' : (A.card : ℝ) + B.card = Fintype.card V := by exact_mod_cast hAc
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB, card_empty, Nat.cast_zero, add_zero] at hAc'
    rw [hAc']
    linarith
  · have hBsum : 2 * L * B.card < ∑ v ∈ B, f v := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty hB fun v hv => by
        simp only [B, mem_filter, mem_univ, true_and] at hv
        push Not at hv
        exact hv
    have hAsum : 0 ≤ ∑ v ∈ A, f v := sum_nonneg fun v _ => hf v
    have : 2 * L * B.card < Fintype.card V * L := by linarith
    have : 2 * (B.card : ℝ) < Fintype.card V := by nlinarith
    linarith

end Common

/-! ### Undirected graphs -/

section Graph

variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ}

private theorem sum_ell_eq [Nonempty V] (adj : V → V → Prop) [DecidableRel adj] (r : ℝ) :
    ∑ v, ell adj r {v} = Fintype.card V * moranExtinctionProb adj r := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [moranExtinctionProb]
  field_simp

omit [DecidableEq V] in
private theorem outDeg_eq_degree (v : V) : outDeg G.Adj v = G.degree v := by
  rw [outDeg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem reflTransGen_of_connected (hG : G.Connected) (u v : V) :
    Relation.ReflTransGen G.Adj u v :=
  (SimpleGraph.reachable_iff_reflTransGen u v).1 (hG.preconnected u v)

-- A neighbour's degree is bounded below by the inverse danger.
omit [DecidableEq V] in
private theorem one_div_degree_le_danger {v w : V} (h : G.Adj v w) :
    1 / (G.degree w : ℝ) ≤ danger G.Adj v := by
  classical
  rw [← outDeg_eq_degree]
  exact single_le_sum (f := fun u => 1 / (outDeg G.Adj u : ℝ)) (fun _ _ => by positivity)
    (by simp [h.symm])

private theorem moranExtinctionProb_pos {adj : V → V → Prop} [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (hsc : ∀ u v, Relation.ReflTransGen adj u v)
    (hn : 2 ≤ Fintype.card V) (hr : 0 < r) : 0 < moranExtinctionProb adj r := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hout := exists_adj_of_reflTransGen hsc hn
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hlow : ∀ v, 0 < ell adj r {v} := by
    intro v
    have hQ := one_div_card_le_danger hsc hn v
    have hQ0 : 0 < danger adj v := lt_of_lt_of_le (by positivity) hQ
    exact lt_of_lt_of_le (by positivity) (danger_div_le_ell hirr hout hr v)
  rw [moranExtinctionProb]
  exact div_pos (sum_pos (fun v _ => hlow v) univ_nonempty) hn0

-- The geometric tail: `∑_{i ∈ J} 3^{-i} ≤ (3/2) 3^{-m}` when every `i ∈ J` is at least `m`.
private theorem sum_inv_three_pow_le (J : Finset ℕ) {m : ℕ} (hJ : ∀ i ∈ J, m ≤ i) :
    ∑ i ∈ J, (1 / 3 : ℝ) ^ i ≤ 3 / 2 * (1 / 3 : ℝ) ^ m := by
  have hsub : J ⊆ Ico m (J.sup id + 1) := fun i hi =>
    mem_Ico.2 ⟨hJ i hi, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  calc ∑ i ∈ J, (1 / 3 : ℝ) ^ i ≤ ∑ i ∈ Ico m (J.sup id + 1), (1 / 3 : ℝ) ^ i :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (1 / 3 : ℝ) ^ m / (1 - 1 / 3) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 3 / 2 * (1 / 3 : ℝ) ^ m := by ring

-- Lemma 37.
private theorem exists_heavy_set (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (hr : 1 < r)
    (hL8 : moranExtinctionProb G.Adj r ≤ 1 / 8) :
    ∃ B : Finset V, B.Nonempty ∧
      (Fintype.card V : ℝ) / (144 * r ^ 2 * moranExtinctionProb G.Adj r) ≤
        ∑ v ∈ B, (G.degree v : ℝ) ∧
      ∀ v ∈ B, 1 / (32 * r ^ 2 * moranExtinctionProb G.Adj r ^ 2) ≤ G.degree v := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hsc := reflTransGen_of_connected hG
  have hirr : ∀ v, ¬ G.Adj v v := fun _ => G.irrefl
  have hout := exists_adj_of_reflTransGen hsc hn
  have hr0 : 0 < r := by linarith
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast Fintype.card_pos
  set L := moranExtinctionProb G.Adj r with hL
  have hL0 : 0 < L := moranExtinctionProb_pos hirr hsc hn hr0
  have hsumL := sum_ell_eq G.Adj r
  rw [← hL, ← hn'] at hsumL
  -- the vertices of low extinction probability
  set A := univ.filter (fun v => ell G.Adj r {v} ≤ 2 * L) with hA
  have hAcard : n < 2 * (A.card : ℝ) :=
    lt_two_mul_card_filter (fun v => extinction_nonneg hout hr0 _) hL0 hsumL
  have hAlow : ∀ v ∈ A, ell G.Adj r {v} ≤ 2 * L := fun v hv => by
    simp only [hA, mem_filter, mem_univ, true_and] at hv; exact hv
  -- Lemma 36 on subsets of `A`
  have h36 : ∀ S ⊆ A, ∑ v ∈ S, danger G.Adj v ≤
      4 * r ^ 2 * (2 * L) * ∑ w ∈ univ.filter (fun w => ∃ v ∈ S, G.Adj v w), ell G.Adj r {w} :=
    fun S hS => sum_danger_le hirr hout hr.le S (by linarith) fun v hv => hAlow v (hS hv)
  have hN : ∀ S : Finset V, ∑ w ∈ univ.filter (fun w => ∃ v ∈ S, G.Adj v w), ell G.Adj r {w} ≤
      n * L := fun S => by
    rw [← hsumL]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
      extinction_nonneg hout hr0 _
  have hA36 : ∑ v ∈ A, danger G.Adj v ≤ 8 * r ^ 2 * n * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hN A) (show 0 ≤ 4 * r ^ 2 * (2 * L) by positivity)
    nlinarith [h36 A subset_rfl]
  -- the vertices of low danger among them
  set c := 32 * r ^ 2 * L ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set A' := A.filter (fun v => danger G.Adj v < c) with hA'
  have hA'card : n < 4 * (A'.card : ℝ) := by
    have hsplit := sum_filter_add_sum_filter_not A (fun v => danger G.Adj v < c)
      (fun v => danger G.Adj v)
    have hcard := card_filter_add_card_filter_not (s := A) (fun v => danger G.Adj v < c)
    have hcard' : (A'.card : ℝ) + (A.filter (fun v => ¬ danger G.Adj v < c)).card = A.card := by
      exact_mod_cast hcard
    have hhigh : c * (A.filter (fun v => ¬ danger G.Adj v < c)).card ≤
        ∑ v ∈ A.filter (fun v => ¬ danger G.Adj v < c), danger G.Adj v := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => by
        simp only [mem_filter] at hv
        push Not at hv
        exact hv.2
    have hlow0 : 0 ≤ ∑ v ∈ A', danger G.Adj v := sum_nonneg fun v _ => danger_nonneg v
    have : c * (A.filter (fun v => ¬ danger G.Adj v < c)).card ≤ 8 * r ^ 2 * n * L ^ 2 := by
      linarith
    have h4 : 4 * ((A.filter (fun v => ¬ danger G.Adj v < c)).card : ℝ) ≤ n := by
      have e : c * (A.filter (fun v => ¬ danger G.Adj v < c)).card =
          (8 * r ^ 2 * L ^ 2) * (4 * ((A.filter (fun v => ¬ danger G.Adj v < c)).card : ℝ)) := by
        rw [hc]; ring
      rw [e] at this
      have h8 : 0 < 8 * r ^ 2 * L ^ 2 := by positivity
      nlinarith
    linarith
  have hA'sub : A' ⊆ A := filter_subset _ _
  -- the neighbourhood of `A'`
  set B := univ.filter (fun w => ∃ v ∈ A', G.Adj v w) with hB
  have hdeg_of_adj : ∀ v ∈ A', ∀ w, G.Adj v w → 1 / c < G.degree w := by
    intro v hv w hvw
    have h1 := one_div_degree_le_danger hvw
    have h2 : danger G.Adj v < c := (mem_filter.1 hv).2
    have hd : (0 : ℝ) < G.degree w := by
      exact_mod_cast (G.degree_pos_iff_exists_adj w).2 ⟨v, hvw.symm⟩
    rw [div_lt_iff₀ hc0]
    rw [div_le_iff₀ hd] at h1
    nlinarith
  refine ⟨B, ?_, ?_, ?_⟩
  · -- `B` is nonempty
    have : 0 < A'.card := by
      have : (0 : ℝ) < A'.card := by linarith
      exact_mod_cast this
    obtain ⟨v, hv⟩ := card_pos.1 this
    obtain ⟨w, hw⟩ := hout v
    exact ⟨w, by simp only [hB, mem_filter, mem_univ, true_and]; exact ⟨v, hv, hw⟩⟩
  · -- the total degree of `B`
    -- the danger classes of `A'`
    have hex : ∀ v, ∃ i : ℕ, danger G.Adj v < 3 ^ i / n := fun v => by
      obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (danger G.Adj v * n) (by norm_num : (1 : ℝ) < 3)
      exact ⟨i, by rw [lt_div_iff₀ hn0]; exact hi⟩
    classical
    let idx : V → ℕ := fun v => Nat.find (hex v)
    have hidx_spec : ∀ v, danger G.Adj v < 3 ^ idx v / n := fun v => Nat.find_spec (hex v)
    have hidx_pos : ∀ v, 1 ≤ idx v := by
      intro v
      by_contra h
      push Not at h
      have h0 : idx v = 0 := by omega
      have := hidx_spec v
      rw [h0, pow_zero] at this
      exact absurd (one_div_card_le_danger hsc hn v) (by rw [← hn']; push Not; exact this)
    have hidx_low : ∀ v, 3 ^ (idx v - 1) / n ≤ danger G.Adj v := by
      intro v
      have := Nat.find_min (hex v) (show idx v - 1 < idx v by have := hidx_pos v; omega)
      push Not at this
      exact this
    set I := A'.image idx
    set Acl : ℕ → Finset V := fun i => A'.filter (fun v => idx v = i)
    set Bcl : ℕ → Finset V := fun i => univ.filter (fun w => ∃ v ∈ Acl i, G.Adj v w)
    -- Lemma 36 on a class: `|B_i| ≥ 3^{i-1} |A_i| / (8 r² ℓ n)`
    have hBcl : ∀ i ∈ I, (Acl i).card * (3 ^ (i - 1) / n) ≤ 8 * r ^ 2 * L * (Bcl i).card := by
      intro i _
      have hsub : Acl i ⊆ A := (filter_subset _ _).trans hA'sub
      have h1 := h36 (Acl i) hsub
      have h2 : ∑ w ∈ univ.filter (fun w => ∃ v ∈ Acl i, G.Adj v w), ell G.Adj r {w} ≤
          (Bcl i).card := by
        rw [← nsmul_one, ← sum_const]
        exact sum_le_sum fun w _ => extinction_le_one hout hr0 _
      have h3 : (Acl i).card * (3 ^ (i - 1) / n) ≤ ∑ v ∈ Acl i, danger G.Adj v := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun v hv => by
          have : idx v = i := (mem_filter.1 hv).2
          rw [← this]; exact hidx_low v
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * r ^ 2 * (2 * L) by positivity)
      nlinarith
    -- each vertex of `B`: `deg w ≥ (2/3) ∑_{i : w ∈ B_i} n 3^{-i}`
    have hdegB : ∀ w ∈ B, 2 / 3 * ∑ i ∈ I.filter (fun i => w ∈ Bcl i), n * (1 / 3 : ℝ) ^ i ≤
        G.degree w := by
      intro w hw
      obtain ⟨v, hv, hvw⟩ : ∃ v ∈ A', G.Adj v w := by
        simp only [hB, mem_filter, mem_univ, true_and] at hw; exact hw
      have hne : (I.filter (fun i => w ∈ Bcl i)).Nonempty :=
        ⟨idx v, mem_filter.2 ⟨mem_image_of_mem idx hv, by
          simp only [Bcl, Acl, mem_filter, mem_univ, true_and]
          exact ⟨v, ⟨hv, rfl⟩, hvw⟩⟩⟩
      set m := (I.filter (fun i => w ∈ Bcl i)).min' hne
      have hm : m ∈ I.filter (fun i => w ∈ Bcl i) := min'_mem _ hne
      obtain ⟨v', hv', hv'w⟩ : ∃ v' ∈ Acl m, G.Adj v' w := by
        have := (mem_filter.1 hm).2
        simp only [Bcl, mem_filter, mem_univ, true_and] at this
        exact this
      have hidx' : idx v' = m := (mem_filter.1 hv').2
      have hdeg : n * (1 / 3 : ℝ) ^ m ≤ G.degree w := by
        have h1 := one_div_degree_le_danger hv'w
        have h2 := hidx_spec v'
        rw [hidx'] at h2
        have hd : (0 : ℝ) < G.degree w := by
          exact_mod_cast (G.degree_pos_iff_exists_adj w).2 ⟨v', hv'w.symm⟩
        have h3 : 1 / (G.degree w : ℝ) < 3 ^ m / n := lt_of_le_of_lt h1 h2
        rw [div_lt_div_iff₀ hd hn0, one_mul] at h3
        rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have htail := sum_inv_three_pow_le (I.filter (fun i => w ∈ Bcl i)) (m := m)
        fun i hi => min'_le _ i hi
      rw [← mul_sum]
      nlinarith
    -- summing over `B`
    have hswap : ∑ w ∈ B, ∑ i ∈ I.filter (fun i => w ∈ Bcl i), n * (1 / 3 : ℝ) ^ i =
        ∑ i ∈ I, (Bcl i).card * (n * (1 / 3 : ℝ) ^ i) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      have : B.filter (fun w => w ∈ Bcl i) = Bcl i := by
        ext w
        simp only [mem_filter, hB, Bcl, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · rintro ⟨v, hv, hvw⟩
          exact ⟨⟨v, (filter_subset _ _) hv, hvw⟩, v, hv, hvw⟩
      rw [this, sum_const, nsmul_eq_mul]
    have hclass : ∀ i ∈ I,
        (Acl i).card / (24 * r ^ 2 * L) ≤ (Bcl i).card * (n * (1 / 3 : ℝ) ^ i) := by
      intro i hi
      have h1 := hBcl i hi
      have hi1 : 1 ≤ i := by
        obtain ⟨v, _, rfl⟩ := mem_image.1 hi
        exact hidx_pos v
      have e3 : (3 : ℝ) ^ (i - 1) * (1 / 3) ^ i = 1 / 3 := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
      rw [div_le_iff₀ (by positivity)]
      have h2 : (Acl i).card * (3 ^ (i - 1) / n) * (n * (1 / 3 : ℝ) ^ i) ≤
          8 * r ^ 2 * L * (Bcl i).card * (n * (1 / 3 : ℝ) ^ i) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have e4 : (Acl i).card * (3 ^ (i - 1) / n) * (n * (1 / 3 : ℝ) ^ i) = (Acl i).card / 3 := by
        rw [show (Acl i).card * (3 ^ (i - 1) / n) * (n * (1 / 3 : ℝ) ^ i) =
          (Acl i).card * (3 ^ (i - 1) * (1 / 3 : ℝ) ^ i) * (n / n) by ring, e3,
          div_self hn0.ne']
        ring
      rw [e4] at h2
      nlinarith
    have hAsum : (A'.card : ℝ) = ∑ i ∈ I, ((Acl i).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise (f := idx) (t := I) (fun v hv => mem_image_of_mem idx hv)]
      push_cast
      rfl
    calc n / (144 * r ^ 2 * L) ≤ 2 / 3 * (A'.card / (24 * r ^ 2 * L)) := by
          rw [div_le_iff₀ (by positivity)]
          have : 2 / 3 * (A'.card / (24 * r ^ 2 * L)) * (144 * r ^ 2 * L) = 4 * A'.card := by
            field_simp; ring
          rw [this]
          linarith
      _ = 2 / 3 * ∑ i ∈ I, ((Acl i).card / (24 * r ^ 2 * L)) := by rw [hAsum, sum_div]
      _ ≤ 2 / 3 * ∑ i ∈ I, (Bcl i).card * (n * (1 / 3 : ℝ) ^ i) := by
          gcongr with i hi
          exact hclass i hi
      _ = ∑ w ∈ B, 2 / 3 * ∑ i ∈ I.filter (fun i => w ∈ Bcl i), n * (1 / 3 : ℝ) ^ i := by
          rw [← mul_sum, hswap]
      _ ≤ ∑ w ∈ B, (G.degree w : ℝ) := sum_le_sum fun w hw => hdegB w hw
  · -- the degrees in `B`
    intro w hw
    obtain ⟨v, hv, hvw⟩ : ∃ v ∈ A', G.Adj v w := by
      simp only [hB, mem_filter, mem_univ, true_and] at hw; exact hw
    exact (hdeg_of_adj v hv w hvw).le

-- Theorem 7.
private theorem le_moranExtinctionProb_of_connected (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hr : 1 < r) :
    (Fintype.card V : ℝ) / (288 * r ^ 2 * G.edgeFinset.card) ≤ moranExtinctionProb G.Adj r := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hsc := reflTransGen_of_connected hG
  have hout := exists_adj_of_reflTransGen hsc hn
  have hr0 : 0 < r := by linarith
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast Fintype.card_pos
  set L := moranExtinctionProb G.Adj r
  have hL0 : 0 < L := moranExtinctionProb_pos (fun _ => G.irrefl) hsc hn hr0
  -- `2 m ≥ n`
  have hm : n ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have h := G.sum_degrees_eq_twice_card_edges
    have h1 : ∀ v, 1 ≤ G.degree v := fun v => by
      obtain ⟨w, hw⟩ := hout v
      exact (G.degree_pos_iff_exists_adj v).2 ⟨w, hw⟩
    have : Fintype.card V ≤ 2 * G.edgeFinset.card := by
      rw [← h, ← card_univ, card_eq_sum_ones]
      exact sum_le_sum fun v _ => h1 v
    rw [hn']
    exact_mod_cast this
  have hm0 : (0 : ℝ) < G.edgeFinset.card := by linarith
  by_cases hL8 : 1 / 8 ≤ L
  · refine le_trans ?_ hL8
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hr2 hm0.le]
  push Not at hL8
  obtain ⟨B, -, hBsum, -⟩ := exists_heavy_set hG hn hr hL8.le
  have hdeg : ∑ v ∈ B, (G.degree v : ℝ) ≤ 2 * G.edgeFinset.card := by
    have h := G.sum_degrees_eq_twice_card_edges
    have : ∑ v ∈ B, G.degree v ≤ 2 * G.edgeFinset.card := by
      rw [← h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    exact_mod_cast this
  have h1 : n / (144 * r ^ 2 * L) ≤ 2 * G.edgeFinset.card := hBsum.trans hdeg
  rw [div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  nlinarith

-- `∑_{k < m} 4^k ≤ 4^m / 3`.
private theorem sum_four_pow_le (m : ℕ) : ∑ k ∈ range m, (4 : ℝ) ^ k ≤ 4 ^ m / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; linarith

-- The last step of Theorem 3: `73728 r⁴ n ℓ³ ≥ 1` gives `ℓ > 1 / (42 r^{4/3} n^{1/3})`.
private theorem one_div_lt_of_cube {r n L : ℝ} (hr : 0 < r) (hn : 0 < n) (hL : 0 < L)
    (h : 1 ≤ 73728 * r ^ 4 * n * L ^ 3) :
    1 / (42 * r ^ ((4 : ℝ) / 3) * n ^ ((1 : ℝ) / 3)) < L := by
  set y := 42 * r ^ ((4 : ℝ) / 3) * n ^ ((1 : ℝ) / 3)
  have hy0 : 0 < y := by positivity
  have hr3 : (r ^ ((4 : ℝ) / 3)) ^ 3 = r ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hn3 : (n ^ ((1 : ℝ) / 3)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  have hy3 : y ^ 3 = 74088 * r ^ 4 * n := by
    simp only [y, mul_pow, hr3, hn3]; norm_num
  have hLy : 1 < L * y := by
    have h1 : (1 : ℝ) ^ 3 < (L * y) ^ 3 := by
      rw [mul_pow, hy3]
      nlinarith [pow_pos hL 3, pow_pos hr 4]
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h1
  rw [div_lt_iff₀ hy0]
  linarith


-- Theorem 3.
private theorem one_div_lt_moranExtinctionProb_of_connected (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hr : 1 < r) :
    1 / (42 * r ^ ((4 : ℝ) / 3) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3)) <
      moranExtinctionProb G.Adj r := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hsc := reflTransGen_of_connected hG
  have hirr : ∀ v, ¬ G.Adj v v := fun _ => G.irrefl
  have hout := exists_adj_of_reflTransGen hsc hn
  have hr0 : 0 < r := by linarith
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  have hn0 : 0 < n := by rw [hn']; exact_mod_cast Fintype.card_pos
  have hn1 : 1 ≤ n := by rw [hn']; exact_mod_cast Fintype.card_pos
  set L := moranExtinctionProb G.Adj r with hL
  have hL0 : 0 < L := moranExtinctionProb_pos hirr hsc hn hr0
  have hsumL := sum_ell_eq G.Adj r
  rw [← hL, ← hn'] at hsumL
  by_cases hL15 : 1 / (15 * r) < L
  · refine lt_trans ?_ hL15
    have hrp : 1 ≤ r ^ ((1 : ℝ) / 3) := Real.one_le_rpow hr.le (by norm_num)
    have hnp : 1 ≤ n ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
    have hr43 : r ^ ((4 : ℝ) / 3) = r * r ^ ((1 : ℝ) / 3) := by
      rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hr0, Real.rpow_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hr43]
    have h1 : r ≤ r * r ^ ((1 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) := by
      have : 1 ≤ r ^ ((1 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) := one_le_mul_of_one_le_of_one_le hrp hnp
      nlinarith
    nlinarith
  push Not at hL15
  have hL8 : L ≤ 1 / 8 := hL15.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  obtain ⟨B, hBne, hBsum, hBdeg⟩ := exists_heavy_set hG hn hr hL8
  set c := 1 / (32 * r ^ 2 * L ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hc6 : 6 ≤ c := by
    have h1 : r * L ≤ 1 / 15 := by
      have h := hL15
      rw [le_div_iff₀ (by positivity)] at h
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have h2 : 32 * r ^ 2 * L ^ 2 ≤ 32 / 225 := by nlinarith [mul_pos hr0 hL0]
    rw [hc, le_div_iff₀ (by positivity)]
    nlinarith
  -- the degree classes of `B`
  have hex : ∀ v, ∃ i : ℕ, (G.degree v : ℝ) < 4 ^ i * c := fun v => by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((G.degree v : ℝ) / c) (by norm_num : (1 : ℝ) < 4)
    exact ⟨i, by rw [div_lt_iff₀ hc0] at hi; exact hi⟩
  classical
  let idx : V → ℕ := fun v => Nat.find (hex v)
  have hidx_spec : ∀ v, (G.degree v : ℝ) < 4 ^ idx v * c := fun v => Nat.find_spec (hex v)
  have hidx_pos : ∀ v ∈ B, 1 ≤ idx v := by
    intro v hv
    by_contra h
    push Not at h
    have h0 : idx v = 0 := by omega
    have := hidx_spec v
    rw [h0, pow_zero, one_mul] at this
    exact absurd (hBdeg v hv) (by push Not; exact this)
  have hidx_low : ∀ v ∈ B, 4 ^ (idx v - 1) * c ≤ G.degree v := by
    intro v hv
    have := Nat.find_min (hex v) (show idx v - 1 < idx v by have := hidx_pos v hv; omega)
    push Not at this
    exact this
  set I := B.image idx with hI
  set Bc : ℕ → Finset V := fun i => B.filter (fun v => idx v = i) with hBc
  set d : ℕ → ℝ := fun i => 4 ^ (i - 1) * c with hd
  have hd0 : ∀ i, 0 < d i := fun i => by positivity
  have hdc : ∀ i, c ≤ d i := fun i => le_mul_of_one_le_left hc0.le (one_le_pow₀ (by norm_num))
  have hI1 : ∀ i ∈ I, 1 ≤ i := fun i hi => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    exact hidx_pos v hv
  have hd4 : ∀ i ∈ I, 4 ^ i * c = 4 * d i := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := hI1 i hi; omega⟩
    simp only [hd, Nat.add_sub_cancel, pow_succ]
    ring
  have hBcne : ∀ i ∈ I, (Bc i).Nonempty := fun i hi => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    exact ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
  have hdegBc : ∀ i ∈ I, ∀ w ∈ Bc i, d i ≤ G.degree w ∧ (G.degree w : ℝ) < 4 * d i := by
    intro i hi w hw
    obtain ⟨hwB, hwi⟩ := mem_filter.1 hw
    refine ⟨?_, ?_⟩
    · have := hidx_low w hwB
      rw [hwi] at this
      exact this
    · have := hidx_spec w
      rw [hwi, hd4 i hi] at this
      exact this
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = ∑ i ∈ I, d i * (Bc i).card := ⟨_, rfl⟩
  -- (19)
  have hDlow : n / (576 * r ^ 2 * L) ≤ D := by
    have h1 : ∑ v ∈ B, (G.degree v : ℝ) ≤ 4 * D := by
      rw [← sum_fiberwise_of_maps_to (g := idx) (t := I) (fun v hv => mem_image_of_mem idx hv),
        hD, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [show 4 * (d i * (Bc i).card) = ∑ _w ∈ Bc i, 4 * d i by
        rw [sum_const, nsmul_eq_mul]; ring]
      exact sum_le_sum fun w hw => (hdegBc i hi w hw).2.le
    have h2 := hBsum.trans h1
    rw [div_le_iff₀ (by positivity)] at h2 ⊢
    nlinarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDlow
  have hDne : D ≠ 0 := hD0.ne'
  have hdiD : ∀ i ∈ I, d i * (Bc i).card ≤ D := fun i hi => by
    rw [hD]
    exact single_le_sum (f := fun i => d i * ((Bc i).card : ℝ))
      (fun j _ => mul_nonneg (hd0 j).le (Nat.cast_nonneg _)) hi
  -- the thresholds
  obtain ⟨lev, hlev⟩ : ∃ f : ℕ → ℝ, f = fun i => c * (Bc i).card / (576 * r ^ 2 * D) :=
    ⟨_, rfl⟩
  have hden : 0 < 576 * r ^ 2 * D := mul_pos (by positivity) hD0
  have hlev0 : ∀ i, 0 ≤ lev i := fun i => by
    rw [hlev]
    exact div_nonneg (mul_nonneg hc0.le (Nat.cast_nonneg _)) hden.le
  have hlev4 : ∀ i ∈ I, lev i ≤ 1 / 4 := by
    intro i hi
    have h1 : c * (Bc i).card ≤ D :=
      (mul_le_mul_of_nonneg_right (hdc i) (Nat.cast_nonneg _)).trans (hdiD i hi)
    simp only [hlev]
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  obtain ⟨X, hX⟩ : ∃ f : ℕ → Finset V,
      f = fun i => univ.filter (fun v => ell G.Adj r {v} ≤ lev i) := ⟨_, rfl⟩
  -- (20)
  have h20 : ∀ i ∈ I, ∑ v ∈ X i, danger G.Adj v ≤ (Bc i).card / 8 := by
    intro i hi
    have h36 := sum_danger_le hirr hout hr.le (X i) (hlev4 i hi) fun v hv => by
      simp only [hX, mem_filter, mem_univ, true_and] at hv; exact hv
    have hN : ∑ w ∈ univ.filter (fun w => ∃ v ∈ X i, G.Adj v w), ell G.Adj r {w} ≤ n * L := by
      rw [← hsumL]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        extinction_nonneg hout hr0 _
    have h1 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 4 * r ^ 2 * lev i from
      mul_nonneg (by positivity) (hlev0 i))
    have h2 : 4 * r ^ 2 * lev i * (n * L) ≤ (Bc i).card / 8 := by
      simp only [hlev, hc]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have e : 4 * r ^ 2 * (1 / (32 * r ^ 2 * L ^ 2) * (Bc i).card / (576 * r ^ 2 * D)) *
          (n * L) * 8 = (Bc i).card * (n / (576 * r ^ 2 * L)) / D := by
        field_simp
        ring
      rw [e, div_le_iff₀ hD0]
      exact mul_le_mul_of_nonneg_left hDlow (Nat.cast_nonneg _)
    linarith
  -- the edges from `B_i` into `X_i`
  have hedges : ∀ i ∈ I, ∑ w ∈ Bc i, ((G.neighborFinset w ∩ X i).card : ℝ) ≤
      d i * (Bc i).card / 2 := by
    intro i hi
    have hlow : ∑ w ∈ Bc i, ((G.neighborFinset w ∩ X i).card : ℝ) / (4 * d i) ≤
        ∑ v ∈ X i, danger G.Adj v := by
      calc ∑ w ∈ Bc i, ((G.neighborFinset w ∩ X i).card : ℝ) / (4 * d i)
          ≤ ∑ w ∈ Bc i, ((G.neighborFinset w ∩ X i).card : ℝ) / G.degree w := by
            refine sum_le_sum fun w hw => ?_
            have ⟨h1, h2⟩ := hdegBc i hi w hw
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (lt_of_lt_of_le (hd0 i) h1) h2.le
        _ = ∑ w ∈ Bc i, ∑ v ∈ X i, if G.Adj w v then 1 / (G.degree w : ℝ) else 0 := by
            refine sum_congr rfl fun w _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
            have hset : G.neighborFinset w ∩ X i = (X i).filter (fun v => G.Adj w v) := by
              ext v
              simp [and_comm]
            rw [hset]
        _ = ∑ v ∈ X i, ∑ w ∈ Bc i, if G.Adj w v then 1 / (G.degree w : ℝ) else 0 := sum_comm
        _ ≤ ∑ v ∈ X i, danger G.Adj v := by
            refine sum_le_sum fun v _ => ?_
            rw [← sum_filter, danger]
            simp only [outDeg_eq_degree]
            exact sum_le_sum_of_subset_of_nonneg (fun w hw => by
              simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.2)
              fun _ _ _ => by positivity
    have := hlow.trans (h20 i hi)
    rw [← sum_div, div_le_iff₀ (by have := hd0 i; positivity)] at this
    linarith
  -- the neighbours of `B_i` outside `X_i`
  obtain ⟨C, hCdef⟩ : ∃ f : ℕ → Finset V,
      f = fun i => univ.filter (fun v => ∃ w ∈ Bc i, G.Adj w v) \ X i := ⟨_, rfl⟩
  have hC : ∀ i ∈ I, d i / 2 ≤ (C i).card := by
    intro i hi
    have hsum : d i * (Bc i).card / 2 ≤ ∑ w ∈ Bc i, ((G.neighborFinset w ∩ C i).card : ℝ) := by
      have hw : ∀ w ∈ Bc i, (G.degree w : ℝ) - (G.neighborFinset w ∩ X i).card =
          (G.neighborFinset w ∩ C i).card := by
        intro w hw
        have hset : G.neighborFinset w ∩ C i = G.neighborFinset w \ X i := by
          ext v
          simp only [hCdef, mem_inter, Finset.mem_sdiff, mem_filter, mem_univ, true_and,
            SimpleGraph.mem_neighborFinset]
          constructor
          · exact fun h => ⟨h.1, h.2.2⟩
          · exact fun h => ⟨h.1, ⟨w, hw, h.1⟩, h.2⟩
        rw [hset, ← SimpleGraph.card_neighborFinset_eq_degree]
        have := card_sdiff_add_card_inter (G.neighborFinset w) (X i)
        have h' : ((G.neighborFinset w \ X i).card : ℝ) + (G.neighborFinset w ∩ X i).card =
            (G.neighborFinset w).card := by exact_mod_cast this
        linarith
      have h1 : d i * (Bc i).card ≤ ∑ w ∈ Bc i, (G.degree w : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun w hw => (hdegBc i hi w hw).1
      rw [← sum_congr rfl hw, sum_sub_distrib]
      linarith [hedges i hi]
    by_contra hlt
    push Not at hlt
    have : ∑ w ∈ Bc i, ((G.neighborFinset w ∩ C i).card : ℝ) < d i * (Bc i).card / 2 := by
      calc ∑ w ∈ Bc i, ((G.neighborFinset w ∩ C i).card : ℝ) < ∑ _w ∈ Bc i, d i / 2 := by
            refine sum_lt_sum_of_nonempty (hBcne i hi) fun w _ => ?_
            exact lt_of_le_of_lt (by exact_mod_cast card_le_card inter_subset_right) hlt
        _ = d i * (Bc i).card / 2 := by rw [sum_const, nsmul_eq_mul]; ring
    linarith
  -- subsets of `C_i` of size `⌈d_i / 2⌉`
  have hC'ex : ∀ i, ∃ T ⊆ C i, i ∈ I → T.card = ⌈d i / 2⌉₊ := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := C i) (n := ⌈d i / 2⌉₊)
        (Nat.ceil_le.2 (hC i hi))
      exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hi⟩
  choose C' hC'sub hC'card using hC'ex
  have hC'bounds : ∀ i ∈ I, d i / 2 ≤ (C' i).card ∧ ((C' i).card : ℝ) ≤ 2 * d i / 3 := by
    intro i hi
    rw [hC'card i hi]
    refine ⟨Nat.le_ceil _, ?_⟩
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ d i / 2 by have := hd0 i; positivity)
    have h6 : 6 ≤ d i := hc6.trans (hdc i)
    linarith
  -- the disjoint parts
  obtain ⟨C'', hC''⟩ : ∃ f : ℕ → Finset V,
      f = fun i => C' i \ (I.filter (fun j => j < i)).biUnion C' := ⟨_, rfl⟩
  have hC''card : ∀ i ∈ I, d i / 4 < (C'' i).card := by
    intro i hi
    have h1 : ((C' i).card : ℝ) ≤ (C'' i).card + ((I.filter (fun j => j < i)).biUnion C').card := by
      have := card_le_card_sdiff_add_card (s := C' i) (t := (I.filter (fun j => j < i)).biUnion C')
      rw [hC'']
      exact_mod_cast this
    have h2 : (((I.filter (fun j => j < i)).biUnion C').card : ℝ) ≤
        ∑ j ∈ I.filter (fun j => j < i), ((C' j).card : ℝ) := by exact_mod_cast card_biUnion_le
    have h3 : ∑ j ∈ I.filter (fun j => j < i), ((C' j).card : ℝ) ≤
        ∑ j ∈ I.filter (fun j => j < i), 2 * d j / 3 :=
      sum_le_sum fun j hj => (hC'bounds j (mem_filter.1 hj).1).2
    have h4 : ∑ j ∈ I.filter (fun j => j < i), d j ≤ d i / 3 := by
      have hi1 := hI1 i hi
      have hsub : I.filter (fun j => j < i) ⊆ (range (i - 1)).image (· + 1) := fun j hj => by
        obtain ⟨hjI, hji⟩ := mem_filter.1 hj
        have := hI1 j hjI
        exact mem_image.2 ⟨j - 1, mem_range.2 (by omega), by omega⟩
      calc ∑ j ∈ I.filter (fun j => j < i), d j ≤ ∑ j ∈ (range (i - 1)).image (· + 1), d j :=
            sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hd0 j).le
        _ = ∑ k ∈ range (i - 1), (4 : ℝ) ^ k * c := by
            rw [sum_image (fun a _ b _ h => by simpa using h)]
            exact sum_congr rfl fun k _ => by simp [hd]
        _ = (∑ k ∈ range (i - 1), (4 : ℝ) ^ k) * c := by rw [sum_mul]
        _ ≤ 4 ^ (i - 1) / 3 * c := mul_le_mul_of_nonneg_right (sum_four_pow_le _) hc0.le
        _ = d i / 3 := by simp only [hd]; ring
    have h3' : ∑ j ∈ I.filter (fun j => j < i), 2 * d j / 3 ≤ 2 / 3 * (d i / 3) := by
      have e : ∑ j ∈ I.filter (fun j => j < i), 2 * d j / 3 =
          2 / 3 * ∑ j ∈ I.filter (fun j => j < i), d j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h5 := (hC'bounds i hi).1
    have := hd0 i
    linarith
  have hdisj : (I : Set ℕ).PairwiseDisjoint C'' := by
    intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro v hvi hvj
    rw [hC''] at hvi hvj
    rcases lt_or_gt_of_ne hij with h | h
    · -- `i < j`: `v ∈ C' i` is removed from `C'' j`
      have : v ∈ (I.filter (fun k => k < j)).biUnion C' :=
        mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, h⟩, (Finset.mem_sdiff.1 hvi).1⟩
      exact (Finset.mem_sdiff.1 hvj).2 this
    · have : v ∈ (I.filter (fun k => k < i)).biUnion C' :=
        mem_biUnion.2 ⟨j, mem_filter.2 ⟨hj, h⟩, (Finset.mem_sdiff.1 hvj).1⟩
      exact (Finset.mem_sdiff.1 hvi).2 this
  have hC''low : ∀ i ∈ I, ∀ v ∈ C'' i, lev i < ell G.Adj r {v} := by
    intro i hi v hv
    rw [hC''] at hv
    have hvC : v ∈ C i := hC'sub i ((Finset.mem_sdiff.1 hv).1)
    rw [hCdef] at hvC
    have hvX : v ∉ X i := (Finset.mem_sdiff.1 hvC).2
    simp only [hX, mem_filter, mem_univ, true_and] at hvX
    push Not at hvX
    exact hvX
  -- summing over the disjoint parts
  have hsum : ∑ i ∈ I, d i / 4 * lev i ≤ n * L := by
    calc ∑ i ∈ I, d i / 4 * lev i ≤ ∑ i ∈ I, (C'' i).card * lev i :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hC''card i hi).le (hlev0 i)
      _ ≤ ∑ i ∈ I, ∑ v ∈ C'' i, ell G.Adj r {v} := by
          refine sum_le_sum fun i hi => ?_
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun v hv => (hC''low i hi v hv).le
      _ = ∑ v ∈ I.biUnion C'', ell G.Adj r {v} := (sum_biUnion hdisj).symm
      _ ≤ ∑ v, ell G.Adj r {v} := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
          extinction_nonneg hout hr0 _
      _ = n * L := hsumL
  have heval : ∑ i ∈ I, d i / 4 * lev i = c / (2304 * r ^ 2) := by
    have e : ∑ i ∈ I, d i / 4 * lev i =
        c / (2304 * r ^ 2 * D) * ∑ i ∈ I, d i * (Bc i).card := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hlev]; field_simp; ring
    rw [e, ← hD]
    field_simp
  rw [heval] at hsum
  have hcube : 1 ≤ 73728 * r ^ 4 * n * L ^ 3 := by
    simp only [hc] at hsum
    rw [div_div, div_le_iff₀ (by positivity)] at hsum
    nlinarith
  exact one_div_lt_of_cube hr0 hn0 hL0 hcube

-- On a graph without isolated vertices, the extinction probability from a mutant set is
-- `MoranPhaseTransition.extinctionProbFrom` with mutant fitness `r` and resident fitness `1`.
theorem extinctionProbFrom_eq_moranPhaseTransition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≠ 0) (r : ℝ) (S : Finset V) :
    extinctionProbFrom (bdMatrix (adjWeight G.Adj) r) S =
      MoranPhaseTransition.extinctionProbFrom G (fun _ => r) (fun _ => 1) S := by
  have hP : BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1) =
      bdMatrix (adjWeight G.Adj) r := by
    ext S T
    simp only [BirthDeathMoran.transitionMatrix, bdMatrix, replacementMatrix, bdWeight,
      Matrix.of_apply]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have hrow : ∑ l, adjWeight G.Adj u l = G.degree u := by
      rw [sum_adjWeight, outDeg_eq_degree]
    rw [hrow]
    congr 2
    simp only [BirthDeathMoran.dispersal, hdeg u, ite_false, adjWeight]
    split_ifs <;> simp
  rw [extinctionProbFrom, MoranPhaseTransition.extinctionProbFrom, hP]

end Graph

/-! ### The theorem -/

/-- **Lower bounds on the extinction probability of the Moran process.** Let `r > 1` and let `V`
be a finite set of `n ≥ 2` vertices. Write `ℓ_r(G)` for the extinction probability of the Moran
process with mutant fitness `r` on `G`, started from one mutant at a uniformly random vertex
(`moranExtinctionProb`).
1. Every loopless digraph `G` on `V` that is strongly connected, so that every vertex reaches
   every vertex along arcs, has `ℓ_r(G) > 1 / (5 r √n)`.
2. Every connected simple graph `G` on `V` has `ℓ_r(G) > 1 / (42 r^{4/3} n^{1/3})`.
3. Every connected simple graph `G` on `V` with `m` edges has `ℓ_r(G) ≥ n / (288 r² m)`.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Theorems 1, 3 and 7. -/
theorem moranExtinctionProb_lower_bounds {r : ℝ} (hr : 1 < r) (hn : 2 ≤ Fintype.card V) :
    (∀ (adj : V → V → Prop) [DecidableRel adj], (∀ v, ¬ adj v v) →
      (∀ u v, Relation.ReflTransGen adj u v) →
        1 / (5 * r * Real.sqrt (Fintype.card V)) < moranExtinctionProb adj r) ∧
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      1 / (42 * r ^ ((4 : ℝ) / 3) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3)) <
        moranExtinctionProb G.Adj r) ∧
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      (Fintype.card V : ℝ) / (288 * r ^ 2 * G.edgeFinset.card) ≤ moranExtinctionProb G.Adj r :=
  ⟨fun _ _ hirr hsc => one_div_lt_moranExtinctionProb_of_digraph hirr hsc hn hr,
    fun _ _ hG => one_div_lt_moranExtinctionProb_of_connected hG hn hr,
    fun _ _ hG => le_moranExtinctionProb_of_connected hG hn hr⟩

/-! ### Large cliques and stars -/

section Limits

-- On a connected graph with at least two vertices, `ℓ_r(G)` is one minus the fixation probability
-- `BirthDeathMoran.fixationProb` with mutant fitness `r` and resident fitness `1`.
private theorem moranExtinctionProb_eq_one_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℝ} (hr : 0 < r) :
    moranExtinctionProb G.Adj r = 1 - BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) := by
  have hdeg : ∀ v, G.degree v ≠ 0 := fun v => by
    obtain ⟨w, hw⟩ := exists_adj_of_reflTransGen (reflTransGen_of_connected hG) hn v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_pos.2 ⟨w, (G.mem_neighborFinset v w).2 hw⟩).ne'
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    positivity
  have hsum : ∀ v : V, extinctionProbFrom (bdMatrix (adjWeight G.Adj) r) {v} =
      1 - BirthDeathMoran.fixationProbFrom G (fun _ => r) (fun _ => 1) {v} := fun v => by
    rw [extinctionProbFrom_eq_moranPhaseTransition G hdeg r {v}]
    have := MoranPhaseTransition.extinctionProbFrom_add_fixationProbFrom hG (fun _ => hr)
      (fun _ => one_pos) {v}
    linarith
  rw [moranExtinctionProb, BirthDeathMoran.fixationProb, sum_congr rfl fun v _ => hsum v,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- **Extinction on large cliques and stars.** Let `r > 1`. Write `ℓ_r(G)` for the extinction
probability of the Moran process with mutant fitness `r` on `G`, started from one mutant at a
uniformly random vertex (`moranExtinctionProb`). On the clique `K_{M+1}`, whose `M + 1` vertices
are pairwise joined, `ℓ_r(K_{M+1}) → 1/r` as `M → ∞`, and on the star `S_{M+1}`, which joins one
centre to `M` leaves, `ℓ_r(S_{M+1}) → 1/r²`.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), §1, which states that the extinction
probability of stars tends to `1/r²` as their size grows; A. Pavlogiannis, J. Tkadlec,
K. Chatterjee and M. A. Nowak, *Amplification on undirected population structures: Comets beat
stars*, Sci. Rep. 7 (2017) 82, Introduction, which states the limits `1 - r⁻²` and `1 - r⁻¹` of
the fixation probabilities on the star and on the clique. -/
theorem tendsto_moranExtinctionProb_top_and_starGraph {r : ℝ} (hr : 1 < r) :
    Tendsto (fun M : ℕ => moranExtinctionProb (⊤ : SimpleGraph (Fin (M + 1))).Adj r) atTop
        (𝓝 (1 / r)) ∧
      Tendsto (fun M : ℕ => moranExtinctionProb (SimpleGraph.starGraph (0 : Fin (M + 1))).Adj r)
        atTop (𝓝 (1 / r ^ 2)) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨-, -, hS, hK, -⟩ :=
    (StarGraphMoran.fixationProb_starGraph (0 : Fin 1) hr0).2.2.2.2.1 hr
  have hcard : ∀ M : ℕ, 1 ≤ M → 2 ≤ Fintype.card (Fin (M + 1)) := fun M hM => by
    rw [Fintype.card_fin]
    omega
  constructor
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hK
    rw [show (1 : ℝ) - (1 - r⁻¹) = 1 / r by rw [one_div]; ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [moranExtinctionProb_eq_one_sub ⊤ SimpleGraph.connected_top (hcard M hM) hr0]
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hS
    rw [show (1 : ℝ) - (1 - r⁻¹ ^ 2) = 1 / r ^ 2 by rw [one_div, inv_pow]; ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [moranExtinctionProb_eq_one_sub _ (SimpleGraph.connected_starGraph 0) (hcard M hM) hr0]

end Limits

end Domains.Biology.Ecology.MoranAmplifierBounds
