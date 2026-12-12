/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.InformationTheory.KraftMcMillan
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Infix

/-!
# Local loads in bipartite coverings

Choosing one shore of each bipartition gives independent surviving sets. A vertex with load
`l` survives a fraction `2⁻ˡ` of all choices. On a complete graph this is a Kraft budget.
Conversely, split a prefix code at its branching prefixes: each pair crosses at a unique
coordinate, and every vertex is charged only at strict prefixes of its own codeword.
-/

namespace SimpleGraph.BicliqueLoads

open Finset MathlibExt.InformationTheory

variable {V I : Type*} [Fintype I] [DecidableEq V] (L R : I → Finset V)

/-- **Separation by a pair of shores.**
Two vertices cross a column if one belongs to its left shore and the other to its right
shore, in either order.

Source: N. Alon, [*On bipartite coverings of graphs and multigraphs*, §3, proof of Theorem 1.4, pp. 6–7](https://arxiv.org/pdf/2307.16784v1#page=6). -/
@[expose] public def Across (i : I) (u v : V) : Prop :=
  u ∈ L i ∧ v ∈ R i ∨ v ∈ L i ∧ u ∈ R i

/-- **Vertex load of a bipartite covering.** Count the indices at which the given vertex
belongs to at least one shore. The load counts memberships, not incident edges; a cover
may separate a pair more than once.

Source: N. Alon, *On bipartite coverings of graphs and multigraphs*,
[§3, pp. 6–7, the quantities $x_j$](https://arxiv.org/pdf/2307.16784v1#page=6). -/
@[expose] public def load (v : V) : ℕ := (univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card

private def choices [DecidableEq I] (v : V) : Finset (I → Bool) := Fintype.piFinset fun i =>
  if v ∈ L i then {false} else if v ∈ R i then {true} else univ

private lemma count_choices [DecidableEq I] (v : V) :
    (choices L R v).card = 2 ^ (Fintype.card I - load L R v) := by
  classical
  rw [choices, Fintype.card_piFinset]
  have eq (i : I) :
      (if v ∈ L i then {false} else if v ∈ R i then {true} else (univ : Finset Bool)).card =
      if ¬(v ∈ L i ∨ v ∈ R i) then 2 else 1 := by
    by_cases a : v ∈ L i <;> by_cases b : v ∈ R i <;> simp [a, b]
  simp_rw [eq, ← prod_filter, prod_const]
  congr 1
  have h := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => v ∈ L i ∨ v ∈ R i)
  simp only [card_univ] at h; unfold load; omega

variable (G : SimpleGraph V) [Fintype V]

private def survivors [DecidableEq I] (f : I → Bool) := univ.filter (fun v => f ∈ choices L R v)

private lemma independent [DecidableEq I] (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v, G.Adj u v → ∃ i, Across L R i u v) (f : I → Bool) :
    G.IsIndepSet (survivors L R f : Set V) := by
  intro u hu v hv _ edge; obtain ⟨i, hi⟩ := cover u v edge
  have val {x : V} (hx : x ∈ survivors L R f) := Fintype.mem_piFinset.mp (mem_filter.mp hx).2 i
  have clash {x y : V} (hx : x ∈ survivors L R f) (hy : y ∈ survivors L R f)
      (lx : x ∈ L i) (ry : y ∈ R i) : False := by
    have h₀ := val hx; have h₁ := val hy
    have ly : y ∉ L i := fun h => Finset.disjoint_left.mp (dis i) h ry
    simp [lx] at h₀; simp [ly, ry, h₀] at h₁
  exact hi.elim (fun h => clash hu hv h.1 h.2) (fun h => clash hv hu h.1 h.2)

/-- **Weighted survivor bound for bipartite coverings.** Suppose each edge of a finite
graph crosses some pair of disjoint shores. If the sum of vertex weights on any independent
set is at most $B$, then $\sum_v w_v/2^{l_v}\le B$, where $l_v$ is the load of vertex $v$.
The shores need not induce bicliques of the original graph: only separation of all its edges
is required.

Source: N. Alon, [*On bipartite coverings of graphs and multigraphs*, Lemma 3.1 and proof of
Theorem 1.4, pp. 6–7](https://arxiv.org/pdf/2307.16784v1#page=6), for the binary survivor
sets. The common independent-set weight bound is used here directly. -/
public theorem weighted_survivor_bound (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v, G.Adj u v → ∃ i, Across L R i u v) (w : V → ℝ) (B : ℝ)
    (bound : ∀ S : Finset V, G.IsIndepSet (S : Set V) → ∑ v ∈ S, w v ≤ B) :
    ∑ v, w v / 2 ^ load L R v ≤ B := by
  classical
  have mass (v : V) : (w v / 2 ^ load L R v) * 2 ^ Fintype.card I =
      ∑ f : I → Bool, if f ∈ choices L R v then w v else 0 := by
    have le : load L R v ≤ Fintype.card I := card_le_univ _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only [filter_mem_eq_inter, univ_inter, count_choices, Nat.cast_pow, Nat.cast_ofNat]
    nth_rw 1 [← Nat.sub_add_cancel le]; rw [pow_add]; field_simp
  apply (mul_le_mul_iff_of_pos_right (show 0 < (2 : ℝ)^Fintype.card I by positivity)).mp
  rw [sum_mul]; simp_rw [mass]; rw [sum_comm]; calc
    _ ≤ ∑ _ : I → Bool, B := sum_le_sum fun f _ => by
      rw [← sum_filter]; exact bound _ (independent L R G dis cover f)
    _ = _ := by simp [mul_comm]

/-- **Complete-graph load inequality.**
Suppose a finite family of disjoint shore pairs separates every two distinct vertices of a
finite complete graph. If $l_v$ counts the columns containing vertex $v$, then
$\sum_v2^{-l_v}\le 1$.

Source: B. Bollobás and A. Scott, [*On separating systems*, §2, proof of Theorem 3, equation (1), p. 3 of the authors’ copy](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=3). -/
public theorem complete_kraft (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v : V, u ≠ v → ∃ i, Across L R i u v) : ∑ v : V, (1 : ℝ) / 2 ^ load L R v ≤ 1 := by
  apply weighted_survivor_bound L R ⊤ dis cover (fun _ => 1) 1
  intro S ind; have hc : S.card ≤ 1 := Finset.card_le_one.mpr (fun u hu v hv => by
    by_contra ne; exact ind hu hv ne ne)
  simpa using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hc)

private abbrev fork (p x y : List Bool) : Prop :=
  ((p ++ [false]) <+: x ∧ (p ++ [true]) <+: y) ∨ ((p ++ [false]) <+: y ∧ (p ++ [true]) <+: x)

private lemma fork_nil (a b : Bool) (x y : List Bool) :
    fork [] (a :: x) (b :: y) ↔ a ≠ b := by cases a <;> cases b <;> simp [fork]

private lemma fork_cons (c a b : Bool) (p x y : List Bool) :
    fork (c :: p) (a :: x) (b :: y) ↔ c = a ∧ c = b ∧ fork p x y := by
  simp only [fork, List.cons_append, List.cons_prefix_cons]; tauto

private lemma unique_fork (x : List Bool) :
    ∀ y : List Bool, ¬x <+: y → ¬y <+: x → ∃! p, fork p x y := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rintro (_ | ⟨b, y⟩) h k
    · simp at k
    by_cases ab : a = b
    · subst b; obtain ⟨p, f, uniq⟩ := ih y (fun z => h (List.cons_prefix_cons.mpr ⟨rfl, z⟩))
        (fun z => k (List.cons_prefix_cons.mpr ⟨rfl, z⟩))
      refine ⟨a :: p, (fork_cons ..).mpr ⟨rfl, rfl, f⟩, ?_⟩; rintro (_ | ⟨c, q⟩) fq
      · exact ((fork_nil ..).mp fq rfl).elim
      · obtain ⟨rfl, _, g⟩ := (fork_cons ..).mp fq; rw [uniq q g]
    · refine ⟨[], (fork_nil ..).mpr ab, ?_⟩; rintro (_ | ⟨c, q⟩) fq
      · rfl
      · obtain ⟨rfl, eq, _⟩ := (fork_cons ..).mp fq; exact (ab eq).elim

private lemma same_length_prefix {p q x : List Bool} (a : p <+: x) (b : q <+: x)
    (eq : p.length = q.length) : p = q := by
  rw [List.prefix_iff_eq_take.mp a, eq, ← List.prefix_iff_eq_take.mp b]

private lemma before {p x : List Bool} {b : Bool} (h : (p ++ [b]) <+: x) :
    p <+: x ∧ p.length < x.length := by
  exact ⟨(List.prefix_append ..).trans h, by simpa using h.length_le⟩

omit [Fintype V] in
/-- **A prefix code gives a biclique partition with bounded local loads.** For prefix-free
binary codewords indexed by the vertices of a complete graph, take one column for each
branching prefix, with nonempty shores for its two children. Each vertex belongs to at
most the length of its codeword many columns. Each distinct pair crosses exactly one
column, the first differing bit. Empty alphabets and singleton vertex sets need no columns.

Source: S. Jukna, [*Covering by bipartite cliques*, binary-vector construction](https://web.vu.lt/mif/s.jukna/boolean/hansel.html),
for equal-length covers. The partition by branching prefixes, with separate budgets at
each vertex, is derived here. -/
public theorem partition_of_prefix_code [Finite V] (c : V → List Bool) (pf : IsPrefixFree c) :
    ∃ (m : ℕ) (P Q : Fin m → Finset V),
      (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧ (⊤ : SimpleGraph V).IsCompleteBetween (P i) (Q i)) ∧
      (∀ u v : V, u ≠ v → ∃! i, Across P Q i u v) ∧ ∀ v, load P Q v ≤ (c v).length := by
  classical
  let _ := Fintype.ofFinite V
  let side (p : List Bool) (b : Bool) := univ.filter fun v : V => (p ++ [b]) <+: c v
  have sm (v : V) (p : List Bool) (b : Bool) : v ∈ side p b ↔ (p ++ [b]) <+: c v := by simp [side]
  let nodes := univ.biUnion fun v : V => (c v).inits.toFinset
  let splits := nodes.filter fun p => (side p false).Nonempty ∧ (side p true).Nonempty
  let e := (Fintype.equivFin (↥splits)).symm
  let word (i : Fin (Fintype.card (↥splits))) := (e i).val
  let P i := side (word i) false; let Q i := side (word i) true
  have test (i u v) : Across P Q i u v ↔ fork (word i) (c u) (c v) := by
    simp only [Across, P, Q, sm, fork]
  refine ⟨_, P, Q, fun i => ?_, fun u v ne => ?_, fun v => ?_⟩
  · have both := (mem_filter.mp (e i).prop).2
    refine ⟨both.1, both.2, fun {x} hx {y} hy => ?_⟩
    change x ≠ y; rintro rfl
    have eq := same_length_prefix ((sm ..).mp hx) ((sm ..).mp hy) (by simp)
    simp at eq
  · obtain ⟨p, cross, unique⟩ := unique_fork (c u) (c v) (pf ne) (pf ne.symm)
    have active : p ∈ splits := by
      apply mem_filter.mpr
      have witness {u v : V} (h : (p ++ [false]) <+: c u ∧ (p ++ [true]) <+: c v) :
          p ∈ nodes ∧ (side p false).Nonempty ∧ (side p true).Nonempty :=
        ⟨mem_biUnion.mpr ⟨u, mem_univ _,
            List.mem_toFinset.mpr ((List.mem_inits ..).mpr (before h.1).1)⟩,
          ⟨u, (sm ..).mpr h.1⟩, ⟨v, (sm ..).mpr h.2⟩⟩
      exact cross.elim witness witness
    let i := e.symm ⟨p, active⟩
    have wi : word i = p := by simp [word, i]
    refine ⟨i, (test ..).mpr (wi ▸ cross), fun j hj => ?_⟩
    apply e.injective; apply Subtype.ext; exact (unique _ ((test ..).mp hj)).trans wi.symm
  · let used := univ.filter (fun i => v ∈ P i ∨ v ∈ Q i)
    have used_spec {i} (hi : i ∈ used) : word i <+: c v ∧ (word i).length < (c v).length :=
      (mem_filter.mp hi).2.elim (fun h => before ((sm ..).mp h)) (fun h => before ((sm ..).mp h))
    have le := Finset.card_le_card_of_injOn (s := used) (t := range (c v).length)
      (fun i => (word i).length) (fun i hi => mem_range.mpr (used_spec hi).2)
      (fun i hi j hj eq => e.injective (Subtype.ext
        (same_length_prefix (used_spec hi).1 (used_spec hj).1 eq)))
    rw [card_range] at le; exact le

/-- **Kraft’s inequality exactly characterizes complete-graph biclique load budgets.**
Given a natural upper budget $l_v$ for each vertex of a finite complete graph, there is
a partition of its edges into bicliques with two nonempty shores and load at most $l_v$ at
each vertex if and only if $\sum_v 2^{-l_v}\le 1$. The loads need not exhaust the budgets.

Sources:
- B. Bollobás and A. Scott, [*On separating systems*, §2, (1), p. 3 of the authors’ copy](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=3), for the necessary load inequality.
- E. Modiano, [MIT 16.36, Lecture 5, slide 6](https://ocw.mit.edu/courses/16-36-communication-systems-engineering-spring-2009/8d1958c0df197247e643e51d3eb5092e_MIT16_36s09_lec05.pdf#page=7), for the finite Kraft converse for prescribed code lengths. The graph partition with these individual upper bounds follows here from branching prefixes. -/
public theorem partition_budget_iff (l : V → ℕ) :
    (∃ (m : ℕ) (P Q : Fin m → Finset V),
      (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧ (⊤ : SimpleGraph V).IsCompleteBetween (P i) (Q i)) ∧
      (∀ u v : V, u ≠ v → ∃! i, Across P Q i u v) ∧ ∀ v, load P Q v ≤ l v) ↔
    ∑ v : V, (1 : ℝ) / 2 ^ l v ≤ 1 := by
  constructor
  · rintro ⟨m, P, Q, sides, part, budget⟩
    have d i : Disjoint (P i) (Q i) := Finset.disjoint_coe.mp (sides i).2.2.disjoint
    apply le_trans _ (complete_kraft P Q d (fun u v ne => (part u v ne).exists))
    exact sum_le_sum fun v _ => by gcongr <;> first | exact budget v | norm_num
  · intro kraft
    obtain ⟨c, pf, len⟩ := (KraftMcMillan.kraft_mcmillan_lengths (β := Bool) l (by decide)).mpr
      (by simpa using kraft)
    obtain ⟨m, P, Q, side, part, le⟩ := partition_of_prefix_code c pf
    exact ⟨m, P, Q, side, part, fun v => len v ▸ le v⟩

omit [Fintype V] in
/-- **Any complete-graph cover can be replaced by a partition without increasing any vertex load.**
The replacement uses nonempty disjoint shores and separates every pair exactly once. The
number of columns is not preserved: the result concerns the local loads simultaneously.

Source: Jukna, [*Covering by bipartite cliques*](https://web.vu.lt/mif/s.jukna/boolean/hansel.html),
for the load inequality. The replacement follows here by the converse Kraft construction. -/
public theorem pareto_partition [Finite V] (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v : V, u ≠ v → ∃ i, Across L R i u v) :
    ∃ (m : ℕ) (P Q : Fin m → Finset V),
      (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧ (⊤ : SimpleGraph V).IsCompleteBetween (P i) (Q i)) ∧
      (∀ u v : V, u ≠ v → ∃! i, Across P Q i u v) ∧ ∀ v, load P Q v ≤ load L R v := by
  let _ := Fintype.ofFinite V
  exact (partition_budget_iff _).mpr (complete_kraft L R dis cover)

/-- **Alon's local independence bound for bipartite covering capacity.**
For $n>0$, let each positive integer $a_v$ bound the size of every independent set containing $v$.
If every edge crosses one of the given disjoint shore pairs and $l_v$ counts the columns containing
$v$, then $\sum_v 1/(a_v2^{l_v})\le1$ and $\sum_v\log_2(n/a_v)\le\sum_v l_v$. The maximum
size of an independent set containing each vertex is an admissible choice.

Source: N. Alon, [*On bipartite coverings of graphs and multigraphs*, Theorem 1.4, p. 3,
and proof, pp. 6–7](https://arxiv.org/pdf/2307.16784v1#page=3). -/
public theorem local_independence_capacity [Nonempty V] (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v, G.Adj u v → ∃ i, Across L R i u v) (a : V → ℕ) (pos : ∀ v, 0 < a v)
    (localBound : ∀ S : Finset V, G.IsIndepSet (S : Set V) → ∀ v ∈ S, S.card ≤ a v) :
    (∑ v, (1 : ℝ) / (a v * 2 ^ load L R v)) ≤ 1 ∧
    (∑ v, Real.logb 2 ((Fintype.card V : ℝ) / a v)) ≤ ∑ v, (load L R v : ℝ) := by
  classical
  have mass := weighted_survivor_bound L R G dis cover (fun v => 1 / (a v : ℝ)) 1 (by
    intro S ind; by_cases empty : S = ∅
    · simp [empty]
    have hS : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    calc ∑ v ∈ S, 1 / (a v : ℝ) ≤ ∑ _ ∈ S, 1 / (S.card : ℝ) :=
           sum_le_sum fun v hv => one_div_le_one_div_of_le hS
             (by exact_mod_cast localBound S ind v hv)
         _ = 1 := by simp [hS.ne'])
  simp only [div_div] at mass; refine ⟨mass, ?_⟩
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have ha (v : V) : (0 : ℝ) < a v := by exact_mod_cast pos v
  let z (v : V) := n / (a v * 2 ^ load L R v)
  have sumZ : ∑ v, z v ≤ n := by
    calc ∑ v, z v = n * (∑ v, (1 : ℝ) / (a v * 2 ^ load L R v)) := by
           rw [mul_sum]; apply sum_congr rfl; intro v _; simp [z, div_eq_mul_inv]
         _ ≤ n := by simpa using mul_le_mul_of_nonneg_left mass hn.le
  have hlog : ∑ v, Real.log (z v) ≤ 0 := by
    calc ∑ v, Real.log (z v) ≤ ∑ v, (z v - 1) := sum_le_sum fun v _ =>
           Real.log_le_sub_one_of_pos (div_pos hn (mul_pos (ha v) (by positivity)))
         _ ≤ 0 := by rw [sum_sub_distrib]; simpa [n] using sub_nonpos.mpr sumZ
  have point (v : V) : Real.log (z v) = Real.log (n / a v) - load L R v * Real.log 2 := by
    rw [show z v = (n / a v) / 2 ^ load L R v by simp [z, div_div],
      Real.log_div (div_pos hn (ha v)).ne' (by positivity), Real.log_pow]
  simp_rw [point] at hlog; rw [sum_sub_distrib, ← sum_mul] at hlog
  simp only [Real.logb, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  exact sub_nonpos.mp hlog

/-- **Capacity equals the sum of the local loads.** For disjoint shores the sum of the
orders of the bipartite pieces is the sum, over vertices, of the number of pieces containing
them. This counts a vertex once per column, whether or not its edges are repeated.

Source: Jukna, [*Covering by bipartite cliques*, opening double count in the proof](https://web.vu.lt/mif/s.jukna/boolean/hansel.html). -/
public theorem sum_load_eq (dis : ∀ i, Disjoint (L i) (R i)) :
    ∑ v : V, load L R v = ∑ i, ((L i).card + (R i).card) := by
  classical
  simp only [load, Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _
  rw [← Finset.sum_filter]; simp only [← Finset.card_eq_sum_ones]
  rw [← Finset.card_union_of_disjoint (dis i)]; congr 1; ext; simp

-- A supporting line for the integer sequence 2^(-t), tight at t=k and t=k+1.
private lemma dyadic_line (t k : ℕ) : (k : ℝ) + 2 - t ≤ 2 ^ (k+1) / 2 ^ t := by
  by_cases ht : t ≤ k+1
  · have hpow : (2 : ℝ)^(k+1) = 2^(k+1-t) * 2^t := by rw [← pow_add, Nat.sub_add_cancel ht]
    rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
    have int := (k+1-t).lt_two_pow_self
    have arith : k+2 ≤ 2^(k+1-t)+t := by omega
    exact_mod_cast (by linarith [show (k : ℝ)+2 ≤ (2 : ℝ)^(k+1-t) + t by exact_mod_cast arith] :
      (k : ℝ)+2-t ≤ (2 : ℝ)^(k+1-t))
  · have ne : k+2 ≤ t := by omega
    have non : (k : ℝ)+2-t ≤ 0 := sub_nonpos.mpr (by exact_mod_cast ne)
    exact non.trans (by positivity)

/-- **Integer lower bound for complete-graph covering capacity.**
For a cover of all pairs of $n$ vertices by disjoint shore pairs, the total of the vertex
loads is at least $(k+2)n-2^{k+1}$ for each nonnegative integer $k$.

Source: B. Bollobás and A. Scott, [*On separating systems*, §2, Theorem 3 and proof, p. 3 of the authors’ copy](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=3), for the sharp bound when $2^k\le n<2^{k+1}$. The displayed supporting-line bound permits arbitrary $k$. -/
public theorem capacity_lower (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v : V, u ≠ v → ∃ i, Across L R i u v) (k : ℕ) :
    (k+2) * Fintype.card V ≤ (∑ v, load L R v) + 2^(k+1) := by
  have h := complete_kraft L R dis cover
  have ar := sum_le_sum (s := (univ : Finset V)) (fun v _ => dyadic_line (load L R v) k)
  have mul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2^(k+1))
  rw [Finset.mul_sum] at mul
  simp only [mul_one_div, mul_one] at mul
  rw [sum_sub_distrib] at ar
  simp only [sum_const, card_univ, nsmul_eq_mul] at ar
  have fin : ((k : ℝ) + 2) * Fintype.card V ≤ (∑ v, (load L R v : ℝ)) + 2^(k+1) := by linarith
  exact_mod_cast fin

private lemma sum_two_levels {A : Type*} [AddCommMonoid A] (S : Finset V) (x y : A) :
    (∑ v : V, if v ∈ S then x else y) = S.card • x + (Fintype.card V - S.card) • y := by
  classical
  rw [Finset.sum_ite]
  simp [Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.card_compl]

/-- **Exact minimum capacity of complete-graph covers and partitions.**
Let $2^k\le n\le2^{k+1}$. A biclique partition of the complete graph has total vertex load
$n(k+2)-2^{k+1}$, with $2^{k+1}-n$ vertices at load $k$ and all others at load $k+1$.
No cover has smaller total load, even if it separates an edge more than once.

Source: B. Bollobás and A. Scott, [*On separating systems*, §2, Theorem 3 and the construction just before it, pp. 2–3 of the authors’ copy](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=3), give the exact cover minimum and an attaining cover with these two loads. Attainment by an edge partition here follows from the individual-budget theorem. -/
public theorem exact_capacity (k : ℕ) (lo : 2 ^ k ≤ Fintype.card V)
    (hi : Fintype.card V ≤ 2 ^ (k + 1)) :
    let n := Fintype.card V
    ∃ (m : ℕ) (P Q : Fin m → Finset V) (short : Finset V),
      (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧ (⊤ : SimpleGraph V).IsCompleteBetween (P i) (Q i)) ∧
      (∀ u v : V, u ≠ v → ∃! i, Across P Q i u v) ∧
      short.card = 2 ^ (k + 1) - n ∧ (∀ v, load P Q v = if v ∈ short then k else k + 1) ∧
      (∑ i, ((P i).card + (Q i).card)) + 2^(k+1) = n * (k + 2) ∧
      ∀ (j : ℕ) (L R : Fin j → Finset V), (∀ i, Disjoint (L i) (R i)) →
        (∀ u v : V, u ≠ v → ∃ i, Across L R i u v) →
        (∑ i, ((P i).card + (Q i).card)) ≤ ∑ i, ((L i).card + (R i).card) := by
  classical
  let n := Fintype.card V; let t := 2 ^ (k + 1) - n
  have t_le : t ≤ n := by dsimp [t, n]; rw [pow_succ]; omega
  obtain ⟨S, _, card⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V))
    (by simpa [n] using t_le)
  have eqn : t+n = 2^(k+1) := Nat.sub_add_cancel hi
  let l (v : V) := if v ∈ S then k else k + 1
  have kraft : ∑ v : V, (1 : ℝ) / 2 ^ l v ≤ 1 := by
    have h (v : V) : (1 : ℝ) / 2 ^ l v = if v ∈ S then 1 / 2^k else 1 / 2^(k+1) := by
      by_cases mem : v ∈ S <;> simp [l, mem]
    simp_rw [h]; rw [sum_two_levels, card]; change _ + (n-t) • _ ≤ _
    have eqcast : (t : ℝ) + n = (2 : ℝ)^k * 2 := by exact_mod_cast (pow_succ 2 k ▸ eqn)
    simp only [nsmul_eq_mul, Nat.cast_sub t_le, pow_succ]; field_simp; linarith
  obtain ⟨m, P, Q, sides, part, budget⟩ := (partition_budget_iff l).mpr kraft
  have d i : Disjoint (P i) (Q i) := Finset.disjoint_coe.mp (sides i).2.2.disjoint
  have lower := capacity_lower P Q d (fun u v ne => (part u v ne).exists) k
  have sl : (∑ v, l v) + 2^(k+1) = n * (k + 2) := by
    rw [show (∑ v, l v) = _ from sum_two_levels S k (k+1), card]; change _ + (n-t) • _ + _ = _
    have split := Nat.sub_add_cancel t_le; simp only [nsmul_eq_mul]; rw [← eqn]
    calc t*k + (n-t)*(k+1) + (t+n) = (n-t+t)*k + (n-t+t)+n := by ring
         _ = n * (k + 2) := by rw [split]; ring
  have upper := sum_le_sum (s := (univ : Finset V)) (fun v _ => budget v)
  change (k+2)*n ≤ _ at lower; rw [Nat.mul_comm] at lower
  have eq : (∑ v, load P Q v) = ∑ v, l v := by omega
  have loads := (sum_eq_sum_iff_of_le (s := (univ : Finset V)) (fun v _ => budget v)).mp eq
  refine ⟨m, P, Q, S, sides, part, card, fun v => loads v (mem_univ _), ?_, ?_⟩
  · rw [← sum_load_eq P Q d, eq]; exact sl
  · intro j L R dis cover; have lower' := capacity_lower L R dis cover k
    rw [← sum_load_eq P Q d, ← sum_load_eq L R dis, eq]
    change (k+2)*n ≤ _ at lower'; rw [Nat.mul_comm] at lower'; omega

/-- **Weighted cover budgets and weighted prefix-code budgets.**
For nonnegative integer vertex weights and a budget $B$, a finite complete graph has a cover
with weighted load at most $B$ if and only if it has a binary prefix-free code with weighted
length at most $B$. A singleton may use an empty codeword.

Sources:
- B. Bollobás and A. Scott, [*On separating systems*, (1), p. 3 of the authors’ copy](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=3), for the graph load inequality.
- E. Modiano, [MIT 16.36, Lecture 5, slide 6](https://ocw.mit.edu/courses/16-36-communication-systems-engineering-spring-2009/8d1958c0df197247e643e51d3eb5092e_MIT16_36s09_lec05.pdf#page=7), for the coding converse. The comparison with weighted graph budgets is derived here. -/
public theorem weighted_cover_iff_code (w : V → ℕ) (B : ℕ) :
    (∃ (m : ℕ) (P Q : Fin m → Finset V), (∀ i, Disjoint (P i) (Q i)) ∧
      (∀ u v : V, u ≠ v → ∃ i, Across P Q i u v) ∧ (∑ v, w v * load P Q v) ≤ B) ↔
    ∃ c : V → List Bool, IsPrefixFree c ∧ (∑ v, w v * (c v).length) ≤ B := by
  constructor
  · rintro ⟨m, P, Q, d, hit, cap⟩
    obtain ⟨c, pf, hc⟩ :=
      (KraftMcMillan.kraft_mcmillan_lengths (β := Bool) (load P Q) (by decide)).mpr
      (by simpa using complete_kraft P Q d hit)
    exact ⟨c, pf, by simpa only [hc] using cap⟩
  · rintro ⟨c, pf, budget⟩; obtain ⟨m, P, Q, sides, part, load_le⟩ := partition_of_prefix_code c pf
    exact ⟨m, P, Q, fun i => Finset.disjoint_coe.mp (sides i).2.2.disjoint,
      fun u v ne => (part u v ne).exists,
      (sum_le_sum fun v _ => Nat.mul_le_mul_left _ (load_le v)).trans budget⟩

private lemma strict_depth {t k : ℕ} (notLo : t ≠ k) (notHi : t ≠ k + 1) :
    (k : ℝ)+2-t < 2^(k+1)/2^t := by
  by_cases le : t ≤ k+1
  · have grow (d : ℕ) : d+3 < 2^(d+2) := by
      induction d with
      | zero => decide
      | succ d ih => rw [show d+1+2 = (d+2)+1 by omega, pow_succ]; omega
    have gap : k+1-t = (k+1-t-2)+2 := by omega
    have strict := grow (k+1-t-2); rw [← gap] at strict
    have bound : k+2 < 2^(k+1-t)+t := by omega
    have hpow : (2 : ℝ)^(k+1) = 2^(k+1-t)*2^t := by rw [← pow_add, Nat.sub_add_cancel le]
    rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
    linarith [show (k : ℝ)+2 < (2 : ℝ)^(k+1-t)+t by exact_mod_cast bound]
  · have far : k+2 ≤ t := by omega
    exact lt_of_le_of_lt (sub_nonpos.mpr (by exact_mod_cast far)) (by positivity)

/-- **Equality forces two adjacent loads, even when a cover repeats edges.**
If a complete-graph cover has total load exactly $(k+2)n-2^{k+1}$, its dyadic load sum
is one and every vertex has load $k$ or $k+1$.

Source: B. Bollobás and A. Scott, [*On separating systems*, §2, Theorem 3 and proof, p. 3 of the authors’ copy](https://people.maths.ox.ac.uk/scott/Papers/separating.pdf#page=3), establish the minimum by balancing integer loads. The necessity for the original load vector of every attaining cover is deduced here. -/
public theorem capacity_equality_loads (dis : ∀ i, Disjoint (L i) (R i))
    (cover : ∀ u v : V, u ≠ v → ∃ i, Across L R i u v) (k : ℕ)
    (tight : (∑ v, load L R v) + 2^(k+1) = Fintype.card V*(k+2)) :
    (∑ v, (1 : ℝ) / 2 ^ load L R v) = 1 ∧ ∀ v, load L R v = k ∨ load L R v = k+1 := by
  let c : ℝ := 2^(k+1); have cp : 0 < c := by dsimp [c]; positivity
  let f (v : V) := (k : ℝ)+2-load L R v
  let g (v : V) := c / 2 ^ load L R v
  have le (v : V) : f v ≤ g v := dyadic_line ..
  have sumf : ∑ v, f v = c := by
    have eq : (∑ v, (load L R v : ℝ)) + c = (Fintype.card V : ℝ)*(k+2) := by
      dsimp [c]; exact_mod_cast tight
    simp only [f, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith
  have sumg : ∑ v, g v = c * ∑ v, 1 / (2 : ℝ)^load L R v := by simp [g, mul_sum, div_eq_mul_inv]
  have capped := complete_kraft L R dis cover
  have equal : (∑ v, f v) = ∑ v, g v := le_antisymm (sum_le_sum fun v _ => le v) (by
    rw [sumf, sumg]; exact (mul_le_mul_of_nonneg_left capped cp.le).trans_eq (mul_one _))
  have point := (sum_eq_sum_iff_of_le (s := (univ : Finset V)) (fun v _ => le v)).mp equal
  rw [sumf, sumg] at equal
  refine ⟨?_, fun v => ?_⟩
  · exact mul_left_cancel₀ cp.ne' (equal.symm.trans (mul_one c).symm)
  · by_contra! bad; exact (strict_depth bad.1 bad.2).ne (point v (mem_univ _))

end SimpleGraph.BicliqueLoads
