/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A subdivided book has extremal number of order at most `n^(3/2)`

A pair with sufficiently many common neighbours can receive its own subdivision vertex.
In a graph avoiding the subdivided book, the rich pairs in each neighbourhood therefore
form a graph with no `k`-clique. Turán's bound in those neighbourhoods and a double count of the
remaining pairs bound the sum of squared degrees.

## References

* Z. Füredi, *On a Turán type problem of Erdős*, Combinatorica 11 (1991), 75–79.
* N. Alon, M. Krivelevich and B. Sudakov, *Turán numbers of bipartite graphs and related
  Ramsey-type questions*, Combinatorics, Probability and Computing 12 (2003), 477–494.
-/

namespace MathlibExt.GraphTheory.SubdividedBookTuranErdosProblem926Wanted

open SimpleGraph Finset

/-- The graph `H_k` on the vertices `x`, `y_1, …, y_k` and `z_{ij}` (`i < j`): `x` is adjacent to
 every `y_i`, and `z_{ij}` is adjacent to exactly `y_i` and `y_j`. -/
@[expose] public def hGraph (k : ℕ) :
    SimpleGraph (Unit ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 < p.2}) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl _, Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr p) => i = p.1.1 ∨ i = p.1.2
    | _, _ => False

/-- Erdős Problem 926: for every `k ≥ 4`, `ex(n; H_k) ≪_k n^{3/2}`: some `C` (depending on `k`)
 bounds the number of edges of every `H_k`-free graph on `n` vertices by `C n^{3/2}`. -/
@[expose] public def extremalNumberThreeHalves : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, ∀ n : ℕ,
    (SimpleGraph.extremalNumber n (hGraph k) : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)

private abbrev Pair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
private abbrev budget (k : ℕ) := 1 + k + Fintype.card (Pair k)

-- After excluding the centre and the branches, every pair still has as many possible
-- representatives as there are pairs in total. Even overlapping choices then satisfy Hall.
private theorem reserve {I V : Type*} [Fintype I] (avoid : Finset V)
    (pool : I → Finset V) (h : ∀ i, avoid.card + Fintype.card I ≤ (pool i).card) :
    ∃ f : I ↪ V, ∀ i, f i ∈ pool i ∧ f i ∉ avoid := by
  classical
  let L (i : I) := pool i \ avoid
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have hc := card_sdiff_add_card_inter (pool i) avoid
    have hu := card_le_card (inter_subset_right (s₁ := pool i) (s₂ := avoid))
    have sub : L i ⊆ s.biUnion L := fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
    have hs := card_le_univ s
    have hg := h i
    apply (show s.card ≤ (L i).card from ?_).trans (card_le_card sub)
    change s.card ≤ (pool i \ avoid).card
    omega)
  exact ⟨⟨f, hf⟩, fun i => mem_sdiff.mp (hm i)⟩

open Classical in
private noncomputable def common {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) :=
  (univ : Finset V).filter fun v => G.Adj a v ∧ G.Adj b v

private def rich {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ q ≤ (common G u v).card

private def localGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (x : V) :
    SimpleGraph (G.neighborSet x) where
  Adj u v := rich G q u.val v.val
  symm := ⟨fun u v h => by
    refine ⟨h.1.symm, ?_⟩
    have eq : common G u.val v.val = common G v.val u.val := by
      classical
      ext w
      simp [common, and_comm]
    rw [← eq]
    exact h.2⟩
  loopless := ⟨fun u h => h.1 rfl⟩

private theorem rich_clique_copy {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (x : V) (b : Fin k ↪ V) (hb : ∀ i, G.Adj x (b i))
    (hr : ∀ p : Pair k, budget k ≤ (common G (b p.val.1) (b p.val.2)).card) :
    (hGraph k).IsContained G := by
  classical
  let A := insert x (univ.map b)
  have hA : A.card ≤ 1 + k := by
    have := card_insert_le x (univ.map b)
    simpa [A, Nat.add_comm] using this
  obtain ⟨z, hz⟩ := reserve A (fun p : Pair k => common G (b p.val.1) (b p.val.2))
    (fun i => (Nat.add_le_add_right hA _).trans (hr i))
  have hcx (i) : x ≠ b i := (hb i).ne
  have hcz (p) : x ≠ z p := fun e => (hz p).2 (e ▸ mem_insert_self ..)
  have hbz (i p) : b i ≠ z p := fun e =>
    (hz p).2 (e ▸ mem_insert_of_mem (mem_map_of_mem b (mem_univ i)))
  let f : Unit ⊕ Fin k ⊕ Pair k → V := Sum.elim (fun _ => x) (Sum.elim b z)
  have inj : Function.Injective f := by
    rintro (a | (i | p)) (a' | (j | r)) he <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at he
    · congr
    · exact (hcx j he).elim
    · exact (hcz r he).elim
    · exact (hcx i he.symm).elim
    · rw [b.injective he]
    · exact (hbz i r he).elim
    · exact (hcz p he.symm).elim
    · exact (hbz j p he.symm).elim
    · rw [z.injective he]
  have hz' (p : Pair k) : G.Adj (b p.val.1) (z p) ∧ G.Adj (b p.val.2) (z p) :=
    (mem_filter.mp (hz p).1).2
  refine ⟨⟨⟨f, ?_⟩, inj⟩⟩
  rintro (a | (i | p)) (a' | (j | r)) h
  all_goals try solve | simp [hGraph, fromRel_adj] at h
  · exact hb j
  · exact (hb i).symm
  · have he : i = r.val.1 ∨ i = r.val.2 := by simpa [hGraph, fromRel_adj] using h
    rcases he with rfl | rfl
    · exact (hz' r).1
    · exact (hz' r).2
  · have he : j = p.val.1 ∨ j = p.val.2 := by simpa [hGraph, fromRel_adj] using h
    rcases he with rfl | rfl
    · exact (hz' p).1.symm
    · exact (hz' p).2.symm

private theorem local_cliqueFree {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : (hGraph k).Free G) (x : V) : (localGraph G (budget k) x).CliqueFree k := by
  classical
  by_contra hn
  obtain ⟨c⟩ := (not_cliqueFree_iff_top_isContained k).mp hn
  let b := c.toEmbedding.trans (Function.Embedding.subtype (· ∈ G.neighborSet x))
  apply h (rich_clique_copy x b (fun i => (c i).property) ?_)
  intro p
  have hi : (completeGraph (Fin k)).Adj p.val.1 p.val.2 := p.property.ne
  exact (show rich G (budget k) _ _ from c.toHom.map_rel' hi).2

-- The relation counts ordered pairs from a neighbourhood which are not rich, including
-- its diagonal. The diagonal will be charged only once per ordered incidence globally.
private def missing {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (x : V) (p : V × V) :
    Prop := G.Adj x p.1 ∧ G.Adj x p.2 ∧ ¬ rich G q p.1 p.2

open Classical in
private theorem local_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k)
    (hf : (hGraph k).Free G) (x : V) :
    G.degree x ^ 2 ≤ (k - 1) * (univ.filter (missing G (budget k) x)).card := by
  classical
  let L := localGraph G (budget k) x
  let N := G.neighborSet x
  have hd : Fintype.card N = G.degree x := G.card_neighborSet_eq_degree x
  let T := (univ : Finset (N × N)).filter (fun p => L.Adj p.1 p.2)
  let B := (univ : Finset (N × N)).filter (fun p => ¬ L.Adj p.1 p.2)
  have ht : T.card = 2 * L.edgeFinset.card := L.two_mul_card_edgeFinset.symm
  have split : T.card + B.card = G.degree x ^ 2 := by
    simpa only [T, B, card_univ, Fintype.card_prod, hd, sq] using
      (card_filter_add_card_filter_not (s := (univ : Finset (N × N))) (p := fun p => L.Adj p.1 p.2))
  have hb : B.card ≤ (univ.filter (missing G (budget k) x)).card := by
    let f (p : N × N) : V × V := (p.1.val, p.2.val)
    apply card_le_card_of_injOn f
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, p.1.property, p.2.property, (mem_filter.mp hp).2⟩
    · intro u _ v _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hcf : L.CliqueFree (k - 1 + 1) := by
    rw [show k - 1 + 1 = k by omega]
    exact local_cliqueFree hf x
  have hT := hcf.card_edgeFinset_le
  have hT' := (Nat.mul_le_mul_left (2 * (k - 1)) hT).trans mul_turanNumber_le
  change 2 * (k - 1) * L.edgeFinset.card ≤ (k - 1 - 1) * Fintype.card N ^ 2 at hT'
  rw [hd] at hT'
  have he : k - 1 - 1 + 1 = k - 1 := by omega
  nlinarith only [hT', congrArg (fun j => (k-1)*j) split,
    congrArg (fun j => (k-1)*j) ht, congrArg (fun j => j * G.degree x ^ 2) he,
    Nat.mul_le_mul_left (k-1) hb]

open Classical in
private theorem count_centres {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    (∑ x : V, (univ.filter (missing G q x)).card) ≤ (q + 1) * Fintype.card V ^ 2 := by
  classical
  let n := Fintype.card V
  have h (p : V × V) : (univ.filter (fun x => missing G q x p)).card ≤
      q + (if p.1 = p.2 then n else 0) := by
    by_cases he : p.1 = p.2
    · have := card_le_univ (univ.filter (fun x => missing G q x p))
      simpa only [ite_eq_left he] using this.trans (Nat.le_add_left n q)
    rw [ite_eq_right he, Nat.add_zero]
    by_cases hr : rich G q p.1 p.2
    · have hzero : univ.filter (fun x => missing G q x p) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => (mem_filter.mp hx).2.2.2 hr
      simp [hzero]
    · have sub : univ.filter (fun x => missing G q x p) ⊆ common G p.1 p.2 := by
        intro x hx
        obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _, h₁.symm, h₂.symm⟩
      exact (card_le_card sub).trans (le_of_not_ge (fun hc => hr ⟨he,hc⟩))
  have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := (univ : Finset (V × V))) (missing G q)
  change (∑ x : V, (univ.filter (missing G q x)).card) =
    ∑ p : V × V, (univ.filter (fun x => missing G q x p)).card at swap
  rw [swap]
  apply (sum_le_sum (s := univ) (fun p _ => h p)).trans_eq
  simpa [Fintype.sum_prod_type, sum_add_distrib, n] using
    (by ring : Fintype.card V * Fintype.card V * q + Fintype.card V * Fintype.card V =
      (q + 1) * Fintype.card V ^ 2)

-- Sum all local estimates before applying Cauchy–Schwarz to the degree sequence.

open Classical in
private theorem degree_moment {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k)
    (hf : (hGraph k).Free G) :
    (∑ x, G.degree x ^ 2) ≤ (k - 1) * (budget k + 1) * Fintype.card V ^ 2 := by
  classical
  have h := sum_le_sum (s := univ) (fun x _ => local_count G hk hf x)
  rw [← mul_sum] at h
  exact h.trans (by simpa only [Nat.mul_assoc] using
    Nat.mul_le_mul_left (k - 1) (count_centres G (budget k)))

private abbrev factor (k : ℕ) := (k - 1) * (budget k + 1)

private theorem squared_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k) (hf : (hGraph k).Free G) :
    (2 * G.edgeFinset.card) ^ 2 ≤ factor k * Fintype.card V ^ 3 := by
  classical
  have hcs : (∑ x, G.degree x) ^ 2 ≤ Fintype.card V * ∑ x, G.degree x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℕ)) (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges] at hcs
  have h := Nat.mul_le_mul_left (Fintype.card V) (degree_moment G hk hf)
  calc
    _ ≤ _ := hcs
    _ ≤ Fintype.card V * (factor k * Fintype.card V ^ 2) := h
    _ = _ := by ring

private theorem real_bound {m n K : ℕ} (h : (2 * m) ^ 2 ≤ K * n ^ 3) :
    (m : ℝ) ≤ (Real.sqrt K / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by positivity), show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num,
      Real.rpow_ofNat]
  have hreal : (2 * (m : ℝ)) ^ 2 ≤ (K : ℝ) * (n : ℝ) ^ 3 := by exact_mod_cast h
  have hm : (2 * (m : ℝ)) ^ 2 ≤ (Real.sqrt K * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow (Real.sqrt (K : ℝ)), Real.sq_sqrt (Nat.cast_nonneg K), hn]
    exact hreal
  have hp : 0 ≤ Real.sqrt (K : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hle := (sq_le_sq₀ (show 0 ≤ 2 * (m : ℝ) by positivity) hp).mp hm
  linarith only [hle]

/-- Füredi's bound for the subdivided book: when `k ≥ 4`, the extremal number is bounded
by a constant depending only on `k` times `n^(3/2)`, for every `n`. -/
public theorem extremalNumberThreeHalves_holds : extremalNumberThreeHalves := by
  intro k hk
  refine ⟨Real.sqrt (factor k) / 2, fun n => ?_⟩
  have hh : (extremalNumber (Fintype.card (Fin n)) (hGraph k) : ℝ) ≤
      Real.sqrt (factor k) / 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    apply (extremalNumber_le_iff_of_nonneg (V := Fin n) (hGraph k) (by positivity)).mpr
    intro G _ hf
    simpa using real_bound (squared_bound G hk hf)
  simpa only [Fintype.card_fin] using hh

end MathlibExt.GraphTheory.SubdividedBookTuranErdosProblem926Wanted
