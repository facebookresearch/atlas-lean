/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.Balanced
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense graphs with sparse subgraphs of a prescribed order

The order of the small subgraph is fixed before the ambient order. Each left vertex sends
one edge into each of several right layers. Count the assignments realizing a prescribed
set of edges on a list of vertices, then avoid all dense prescriptions simultaneously.

The prescribed-order problem is from UnsolvedMath record UM-30007041 (`EP-803`),
`ulamai/UnsolvedMath` v1.8.0, CC BY 4.0. The 1970 original asks for some balanced subgraph
whose order tends to infinity with the ambient order. Alon's Proposition 2.1 refutes that
form by bounding balanced subgraphs of all orders simultaneously. The argument here proves
the recorded fixed-order negation instead; it makes no simultaneous claim.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.BalancedSubgraphLogDensityErdosProblem803Wanted

open Classical in
/-- **Erdős Problem 803 (balanced subgraphs of graphs with $n \log n$ edges).**
The assertion asks for absolute constants $D$ and $c>0$. For each prescribed $m\ge1$ and all
sufficiently large $n$ (depending on $m$), every simple graph on $n$ vertices with at least
$n\ln n$ edges must contain a subgraph $H$ on exactly $m$ vertices with at least $cm\ln m$
edges and $\Delta(H)\le D\,\delta(H)$. The subgraph need not be induced. This is the assertion
whose [negation](balanced-dense-subgraphs-refuted.md) is considered separately.

Sources:
- T. F. Bloom, [Erdős Problem 803](https://www.erdosproblems.com/803), for the prescribed-order
  question. Natural logarithms are used here.
- N. Alon, *Problems and results in extremal combinatorics, II*,
  [§2, p. 2](https://web.math.princeton.edu/~nalon/PDFS/extremalII1.pdf#page=2), states the
  prescribed-order question with base-two logarithms.
- P. Erdős and M. Simonovits, *Some extremal problems in graph theory*,
  [Open Problems, p. 389](https://static.renyi.hu/~miki/1970-22ErdSimCube.pdf#page=13), ask
  instead for a balanced subgraph of some order tending to infinity with the ambient order. -/
def balancedDenseSubgraphs : Prop :=
  ∃ D c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (n : ℝ) * Real.log n ≤ G.edgeSet.ncard →
      ∃ H : G.Subgraph, H.verts.ncard = m ∧ H.coe.IsBalanced D ∧
        c * m * Real.log m ≤ H.edgeSet.ncard

-- A prescription on r different inputs leaves exactly |X|-r free coordinates. A union
-- bound on the number of functions rules out all the forbidden prescriptions at once.
private theorem avoid {C I X Y : Type*} [Fintype C] [Fintype I] [Finite X] [Fintype Y]
    (key : C → I → X) (out : C → I → Y)
    (pos : 0 < Fintype.card Y) (small : Fintype.card C < Fintype.card Y ^ Fintype.card I) :
    ∃ f : X → Y, ∀ c, Function.Injective (key c) → ¬ ∀ i, f (key c i) = out c i := by
  classical
  let _ := Fintype.ofFinite X
  by_cases short : Fintype.card X < Fintype.card I
  · obtain ⟨y⟩ := Fintype.card_pos_iff.mp pos
    exact ⟨fun _ ↦ y, fun _ hi ↦ (short.not_ge (Fintype.card_le_of_injective _ hi)).elim⟩
  have space := Nat.le_of_not_gt short
  let bad := fun c ↦ Finset.univ.filter (fun f : X → Y ↦
    Function.Injective (key c) ∧ ∀ i, f (key c i) = out c i)
  have each (c : C) : (bad c).card ≤ Fintype.card Y ^ (Fintype.card X - Fintype.card I) := by
    by_cases inj : Function.Injective (key c)
    · let e : I ↪ X := ⟨key c, inj⟩
      let rem := (Set.range e)ᶜ
      let restrict := fun f : ↥(bad c) ↦ fun x : rem ↦ f.val x.val
      have hi : Function.Injective restrict := by
        intro f g eq; apply Subtype.ext; funext x
        by_cases mem : x ∈ Set.range e
        · obtain ⟨i, rfl⟩ := mem
          exact ((Finset.mem_filter.mp f.property).2.2 i).trans
            ((Finset.mem_filter.mp g.property).2.2 i).symm
        · exact congrFun eq ⟨x, mem⟩
      have h := Fintype.card_le_of_injective restrict hi
      have hr : Fintype.card rem = Fintype.card X - Fintype.card I := by
        change Fintype.card ↥((Set.range e)ᶜ) = _; rw [Fintype.card_compl_set, Fintype.card_range]
      simpa only [Fintype.card_coe, Fintype.card_fun, hr] using h
    · simp [bad, inj]
  have less : (Finset.univ.biUnion bad).card < Fintype.card (X → Y) := by
    calc _ ≤ ∑ c, (bad c).card := Finset.card_biUnion_le
         _ ≤ ∑ _ : C, Fintype.card Y ^ (Fintype.card X - Fintype.card I) :=
           Finset.sum_le_sum (fun c _ ↦ each c)
         _ < _ := by
           simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
           conv_rhs => rw [← Nat.add_sub_of_le space, pow_add]
           exact Nat.mul_lt_mul_of_pos_right small (pow_pos pos _)
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.biUnion bad).card < (Finset.univ : Finset (X → Y)).card from less)
  refine ⟨f, fun c hi match' ↦ hf (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, match'⟩

-- A slot is a left vertex and the index of a right layer. Its value chooses the
-- neighbor in that layer; hence distinct slots always describe distinct edges.
private abbrev Side (d q : ℕ) := Fin d × Fin q
private abbrev Slot (d q : ℕ) := Side d q × Fin d

-- A code gives the labels of m vertices (forgetting the side), then 2m ordered
-- pairs of positions in this list. An actual family of edges reconstructs its slots.
private abbrev Code (d q m : ℕ) := (Fin m → Side d q) × (Fin (2 * m) → Fin m × Fin m)

private def key {d q m : ℕ} (c : Code d q m) (i : Fin (2 * m)) : Slot d q :=
  (c.1 (c.2 i).1, (c.1 (c.2 i).2).1)

private def out {d q m : ℕ} (c : Code d q m) (i : Fin (2 * m)) : Fin q := (c.1 (c.2 i).2).2

private theorem codeCount {d q m : ℕ} (hm : 0 < m) (hq : 0 < q) (bound : d * m ^ 4 < q) :
    Fintype.card (Code d q m) < q ^ (2 * m) := by
  simp only [Code, Side, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (d * q) ^ m * (m * m) ^ (2 * m) = (d * m ^ 4 * q) ^ m := by
         rw [pow_mul, ← mul_pow]; congr 1; ring
       _ < (q * q) ^ m := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right bound hq) hm.ne'
       _ = q ^ (2 * m) := by rw [pow_mul, pow_two]

private def rightEnd {d q : ℕ} (f : Slot d q → Fin q) (s : Slot d q) : Side d q := (s.2, f s)

private def ends {d q n : ℕ} (e : Side d q ⊕ Side d q ≃ Fin n) (f : Slot d q → Fin q)
    (s : Slot d q) : Sym2 (Fin n) := s(e (.inl s.1), e (.inr (rightEnd f s)))

private theorem ends_injective {d q n : ℕ} (e : Side d q ⊕ Side d q ≃ Fin n)
    (f : Slot d q → Fin q) : Function.Injective (ends e f) := by
  intro a b eq
  rcases Sym2.eq_iff.mp eq with ⟨hl, hr⟩ | ⟨hl, _⟩
  · exact Prod.ext (Sum.inl.inj (e.injective hl)) (congrArg Prod.fst (Sum.inr.inj (e.injective hr)))
  · exact (Sum.inl_ne_inr (e.injective hl)).elim

private theorem simple_edges {d q n : ℕ} (e : Side d q ⊕ Side d q ≃ Fin n)
    (f : Slot d q → Fin q) : (SimpleGraph.fromEdgeSet (Set.range (ends e f))).edgeSet =
      Set.range (ends e f) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  apply sdiff_eq_left.mpr; rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ diag
  exact Sum.inl_ne_inr (e.injective (Sym2.mk_isDiag_iff.mp diag))

private theorem sparse_of_avoids {d q n m : ℕ} (e : Side d q ⊕ Side d q ≃ Fin n)
    (f : Slot d q → Fin q) (avoids : ∀ c : Code d q m,
      Function.Injective (key c) → ¬ ∀ i, f (key c i) = out c i)
    (H : (SimpleGraph.fromEdgeSet (Set.range (ends e f))).Subgraph) (hm : H.verts.ncard = m) :
    H.edgeSet.ncard < 2 * m := by
  classical
  by_contra! many
  let num := Fintype.equivFinOfCardEq (α := H.verts) (n := m)
    (by simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hm)
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 * m)) (β := H.edgeSet)
    (by simpa only [Fintype.card_fin, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using many)
  have rep (i) : ∃ s, ends e f s = (pick i).val := by
    have h := H.edgeSet_subset (pick i).property; rwa [simple_edges] at h
  choose s hs using rep
  have present (i) : H.Adj (e (.inl (s i).1)) (e (.inr (rightEnd f (s i)))) := by
    apply H.mem_edgeSet.mp; change ends e f (s i) ∈ H.edgeSet; rw [hs]; exact (pick i).property
  let left := fun i ↦ num ⟨_, H.edge_vert (present i)⟩
  let right := fun i ↦ num ⟨_, H.edge_vert (H.adj_symm (present i))⟩
  let names := fun j : Fin m ↦ Sum.elim id id (e.symm (num.symm j).val)
  let c : Code d q m := (names, fun i ↦ (left i, right i))
  have first (i) : names (left i) = (s i).1 := by simp [names, left]
  have last (i) : names (right i) = rightEnd f (s i) := by simp [names, right]
  have inputs (i) : key c i = s i := by
    change (names (left i), (names (right i)).1) = s i; rw [first i, last i]; rfl
  apply avoids c
  · intro i j eq; rw [inputs, inputs] at eq; apply pick.injective; apply Subtype.ext
    rw [← hs, ← hs, eq]
  · intro i; rw [inputs]; change f (s i) = (names (right i)).2; rw [last]; rfl

/-- **Dense bipartite graphs sparse on every subgraph of a prescribed order.**
For integers $m>0$, $d\ge0$ and $q>dm^4$, there is a simple bipartite graph
on $2dq$ vertices with $d^2q$ edges in which every $m$-vertex subgraph has fewer than $2m$
edges. The order $m$ is fixed before the graph is chosen.

Source: N. Alon, [*Problems and results in extremal combinatorics, II*, §2, pp. 2–3](https://web.math.princeton.edu/~nalon/PDFS/extremalII1.pdf#page=2),
uses independent choices into right layers of different sizes. The equal-sized-layer
construction and this bound for all subgraphs of prescribed order are proved here. -/
theorem exists_sparse_prescribed_order (m d q : ℕ) (hm : 0 < m)
    (hq : d * m ^ 4 < q) : ∃ G : SimpleGraph (Fin (2 * d * q)),
    G.Colorable 2 ∧ G.edgeSet.ncard = d ^ 2 * q ∧
      ∀ H : G.Subgraph, H.verts.ncard = m → H.edgeSet.ncard < 2 * m := by
  classical
  let e := Fintype.equivFinOfCardEq (α := Side d q ⊕ Side d q) (n := 2 * d * q)
    (by simp [Side]; ring)
  have pos : 0 < q := by omega
  obtain ⟨f, hf⟩ := avoid (key (d := d) (q := q) (m := m)) out
    (by simpa using pos) (by simpa using codeCount hm pos hq)
  let G := SimpleGraph.fromEdgeSet (Set.range (ends e f))
  let side := fun v ↦ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (e.symm v) : Fin 2)
  refine ⟨G, ⟨SimpleGraph.Coloring.mk side ?_⟩, ?_, sparse_of_avoids e f hf⟩
  · intro u v adj
    obtain ⟨s, eq⟩ := ((SimpleGraph.fromEdgeSet_adj ..).mp adj).1
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [side]
  · rw [simple_edges, Set.ncard_range_of_injective (ends_injective e f)]
    simp [Slot, Side, Nat.card_eq_fintype_card]; ring

/-- **Arbitrarily large multiples of logarithmic density with prescribed-order sparsity.**
For each positive integer $m$ and natural number $C$ there are arbitrarily large bipartite
simple graphs with $n$ vertices and at least $C n\ln n$ edges in which every subgraph on
exactly $m$ vertices has fewer than $2m$ edges, regardless of its degree balance.

Source: N. Alon, [§2, proof of Proposition 2.1, pp. 2–4](https://web.math.princeton.edu/~nalon/PDFS/extremalII1.pdf#page=2),
for the layered construction behind the simultaneous bound on balanced subgraphs. This
prescribed-order result for unrestricted subgraphs is proved here with equal-sized layers. -/
theorem exists_mul_logDense_sparse_order (m : ℕ) (hm : 0 < m) (C : ℕ) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Colorable 2 ∧ C * (n : ℝ) * Real.log n ≤ G.edgeSet.ncard ∧
      ∀ H : G.Subgraph, H.verts.ncard = m → H.edgeSet.ncard < 2 * m := by
  let A := 2 * (m ^ 4 + 1)
  let x := N + 2 * m + A + 10 * (C + 1)
  let d := x ^ 2
  let q := d * (m ^ 4 + 1)
  let n := 2 * d * q
  have x10 : 10 ≤ x := by dsimp [x]; omega
  have x1 : 1 ≤ x := by omega
  have xd : x ≤ d := by simpa [d, pow_two] using Nat.mul_le_mul_left x x1
  have hq : d * m ^ 4 < q := by dsimp [q]; rw [Nat.mul_add_one]; omega
  obtain ⟨G, bip, card, sparse⟩ := exists_sparse_prescribed_order m d q hm hq
  have formula : n = A * x ^ 4 := by dsimp [A, n, d, q]; ring
  have Apos : 0 < A := by dsimp [A]; positivity
  have qpos : 0 < q := by omega
  have Nn : N ≤ n := by
    have dn : d ≤ n := by dsimp [n]; nlinarith [Nat.mul_le_mul_left (2 * d) qpos]
    dsimp [x] at xd; omega
  refine ⟨n, Nn, G, bip, ?_, sparse⟩
  change C * (n : ℝ) * Real.log n ≤ G.edgeSet.ncard
  have logBound : Real.log (n : ℝ) ≤ 5 * x := by
    rw [formula, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hA := Real.log_le_sub_one_of_pos (by exact_mod_cast Apos : (0 : ℝ) < A)
    have hx := Real.log_le_sub_one_of_pos (by exact_mod_cast x1 : (0 : ℝ) < x)
    have ax : (A : ℝ) ≤ x := by exact_mod_cast (show A ≤ x by dsimp [x]; omega)
    norm_num; linarith
  have dx : (10 : ℝ) * C * x ≤ d := by
    have hx : 10 * (C : ℝ) ≤ x := by exact_mod_cast (show 10 * C ≤ x by dsimp [x]; omega)
    change _ ≤ ((x ^ 2 : ℕ) : ℝ)
    push_cast; nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) x)]
  calc _ = (n : ℝ) * (C * Real.log n) := by ring
       _ ≤ (n : ℝ) * (d / 2 : ℝ) := by
          gcongr; nlinarith [mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg (α := ℝ) C)]
       _ = _ := by rw [card]; dsimp [n]; push_cast; ring

/-- **Logarithmic density with sparse subgraphs of a prescribed order.**
For each positive integer $m$ there are arbitrarily large bipartite simple graphs with $n$
vertices and at least $n\ln n$ edges, but fewer than $2m$ edges in every $m$-vertex subgraph.

Source: [Erdős Problem 803](https://www.erdosproblems.com/803), for the prescribed-order
question. This balance-free bound for that order is proved here. -/
theorem exists_logDense_sparse_order (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Colorable 2 ∧ (n : ℝ) * Real.log n ≤ G.edgeSet.ncard ∧
      ∀ H : G.Subgraph, H.verts.ncard = m → H.edgeSet.ncard < 2 * m := by
  simpa only [Nat.cast_one, one_mul] using exists_mul_logDense_sparse_order m hm 1 N

/-- **Prescribed-order sparsity at the base-two edge threshold.**
For every positive integer $m$ there are arbitrarily large bipartite simple graphs on $n$
vertices with at least $n\log_2 n$ edges and fewer than $2m$ edges in every subgraph of order $m$.

Source: N. Alon, [§2, p. 2](https://web.math.princeton.edu/~nalon/PDFS/extremalII1.pdf#page=2),
for the base-two threshold in the prescribed-order question. The unrestricted local edge
bound is a consequence of the equal-sized-layer construction proved here. -/
theorem exists_logTwoDense_sparse_order (m N : ℕ) (hm : 0 < m) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Colorable 2 ∧
      (n : ℝ) * (Real.log n / Real.log 2) ≤ G.edgeSet.ncard ∧
      ∀ H : G.Subgraph, H.verts.ncard = m → H.edgeSet.ncard < 2 * m := by
  obtain ⟨n, hn, G, bip, dense, localbound⟩ := exists_mul_logDense_sparse_order m hm 2 N
  refine ⟨n, hn, G, bip, ?_, localbound⟩
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  have h : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * Real.log 2 - 1) (Real.log_natCast_nonneg n)]
  calc _ ≤ (n : ℝ) * (2 * Real.log n) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
       _ = (2 : ℝ) * n * Real.log n := by ring
       _ ≤ _ := by exact_mod_cast dense

/-- **Resolution of Erdős Problem 803.**
The [prescribed-order assertion](balanced-dense-subgraphs.md) is false. There are no absolute
constants $D$ and $c>0$ such that for every $m\ge1$, all sufficiently large graphs with $n$
vertices and at least $n\ln n$ edges contain a $D$-balanced subgraph on exactly $m$ vertices
with at least $cm\ln m$ edges.

Sources:
- T. F. Bloom, [Erdős Problem 803](https://www.erdosproblems.com/803), for the prescribed-order
  formulation. The proof here uses equal-sized layers and needs no balance condition at the
  prescribed order.
- N. Alon, *Problems and results in extremal combinatorics, II*,
  [§2, Proposition 2.1 and proof, pp. 2–4](https://web.math.princeton.edu/~nalon/PDFS/extremalII1.pdf#page=2),
  disproved the Erdős–Simonovits question by a simultaneous bound for balanced subgraphs,
  not by the fixed-order unrestricted bound proved here.
- P. Erdős and M. Simonovits, *Some extremal problems in graph theory*,
  [Open Problems, p. 389](https://static.renyi.hu/~miki/1970-22ErdSimCube.pdf#page=13), ask
  for some balanced subgraph of growing order, not for a subgraph of each prescribed order. -/
theorem balancedDenseSubgraphs_refuted : ¬ balancedDenseSubgraphs := by
  rintro ⟨D, c, hc, claimed⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (Real.exp (2 / c)))
  have mpos : 0 < m := by exact_mod_cast (zero_lt_one.trans ((le_max_left ..).trans_lt hm))
  have logbig : 2 / c < Real.log m :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast mpos)).mpr ((le_max_right ..).trans_lt hm)
  have need : 2 ≤ c * Real.log m := by linarith [(div_lt_iff₀ hc).mp logbig]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (claimed m mpos)
  obtain ⟨n, large, G, _, dense, sparse⟩ := exists_logDense_sparse_order m mpos N
  obtain ⟨H, size, _, heavy⟩ := hN n large G dense
  have few : (H.edgeSet.ncard : ℝ) < 2 * m := by exact_mod_cast sparse H size
  nlinarith [mul_le_mul_of_nonneg_right need (Nat.cast_nonneg (α := ℝ) m)]

end MathlibExt.GraphTheory.BalancedSubgraphLogDensityErdosProblem803Wanted
