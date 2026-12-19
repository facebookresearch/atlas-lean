/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Completing sparse triangle-free graphs to diameter at most two

Plant copies of a fixed triangle-free graph of small independence ratio. The vertices of each
copy are farther than two steps apart in the original graph, and the copies use disjoint vertex
sets. This prevents all mixed triangles. A maximal triangle-free extension then has diameter at
most two, and every neighborhood is bounded by the independence number of the planted graph.
This proves the uniform little-oh conclusion, not Alon's sharper quantitative rate.

The two problem statements are from UnsolvedMath records UM-30006735 (`EP-134`) and UM-30006954
(`EP-618`), `ulamai/UnsolvedMath` v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace SimpleGraph.TriangleFreeCompletion

variable {V : Type*} [Fintype V]

private def Near (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

omit [Fintype V] in
private theorem Near.symm {G : SimpleGraph V} {x y : V} (h : Near G x y) : Near G y x := by
  rcases h with eq | adj | ⟨z, xz, zy⟩
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inl adj.symm)
  · exact Or.inr (Or.inr ⟨z, zy.symm, xz.symm⟩)

open Classical in
private theorem near_count (G : SimpleGraph V) (x : V) :
    (Finset.univ.filter (Near G x)).card ≤ (G.maxDegree + 1) ^ 2 := by
  let U := G.neighborFinset x
  let Z := U.biUnion (fun v ↦ G.neighborFinset v)
  have cover : Finset.univ.filter (Near G x) ⊆ insert x (U ∪ Z) := by
    intro y h
    rcases (Finset.mem_filter.mp h).2 with rfl | xy | ⟨w, xw, wy⟩
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((G.mem_neighborFinset ..).mpr xy))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, (G.mem_neighborFinset ..).mpr xw, (G.mem_neighborFinset ..).mpr wy⟩))
  have bound (v : V) : (G.neighborFinset v).card ≤ G.maxDegree := by
    rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree _
  have hU : U.card ≤ G.maxDegree := bound x
  have hZ : Z.card ≤ U.card * G.maxDegree := calc
    _ ≤ ∑ z ∈ U, (G.neighborFinset z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ U, G.maxDegree := Finset.sum_le_sum (fun v _ ↦ bound v)
    _ = _ := by simp
  have h := (Finset.card_le_card cover).trans (Finset.card_insert_le ..)
  have := Finset.card_union_le U Z
  nlinarith [Nat.mul_le_mul_right G.maxDegree hU]

open Classical in
private theorem separated (G : SimpleGraph V) (r : ℕ) (S : Finset V)
    (room : r * (G.maxDegree + 1) ^ 2 ≤ S.card) : ∃ A ⊆ S, A.card = r ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Near G x y := by
  induction r generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at room
    have hpos : 0 < (G.maxDegree + 1) ^ 2 := by positivity
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let B := Finset.univ.filter (Near G v)
    have near (y : V) : y ∈ B ↔ Near G v y := by simp [B]
    have hvB := (near v).mpr (Or.inl rfl)
    have hb : B.card ≤ (G.maxDegree + 1) ^ 2 := near_count G v
    have lower := Finset.le_card_sdiff B S
    obtain ⟨A, sub, size, far⟩ := ih (S \ B) (by omega)
    have outside {x} (hx : x ∈ A) := (Finset.mem_sdiff.mp (sub hx)).2
    have notin : v ∉ A := fun h ↦ outside h hvB
    refine ⟨insert v A, Finset.insert_subset hv (sub.trans Finset.sdiff_subset),
      by simp [notin, size], ?_⟩
    intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with hxe | hxa <;> rcases Finset.mem_insert.mp hy with hye | hya
    · exact (ne (hxe.trans hye.symm)).elim
    · subst x; exact fun h ↦ outside hya ((near _).mpr h)
    · subst y; exact fun h ↦ outside hxa ((near _).mpr h.symm)
    · exact far _ hxa _ hya ne

-- If all new edges are confined to A, the only possible mixed triangles either contain
-- a new edge with two old neighbors, or two new edges with an old edge inside A.
omit [Fintype V] in
private theorem join_block {K F : SimpleGraph V} {A : Finset V}
    (old : K.CliqueFree 3) (new : F.CliqueFree 3)
    (inside : ∀ {u v}, F.Adj u v → u ∈ A ∧ v ∈ A)
    (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Near K x y) : (K ⊔ F).CliqueFree 3 := by
  classical
  intro tri ht
  obtain ⟨x, y, z, xy, xz, yz, htri⟩ := is3Clique_iff.mp ht
  have mixed {a b c} (ab : F.Adj a b) (ac : K.Adj a c) (bc : K.Adj b c) : False :=
    apart _ (inside ab).1 _ (inside ab).2 ab.ne (.inr (.inr ⟨c, ac, bc.symm⟩))
  have mixed' {a b c} (ab : F.Adj a b) (ac : F.Adj a c) (bc : K.Adj b c) : False :=
    apart _ (inside ab).2 _ (inside ac).2 bc.ne (.inr (.inl bc))
  rcases xy with xy | xy <;> rcases xz with xz | xz <;> rcases yz with yz | yz
  · exact old tri (is3Clique_iff.mpr ⟨_, _, _, xy, xz, yz, htri⟩)
  · exact mixed yz xy.symm xz.symm
  · exact mixed xz xy yz.symm
  · exact mixed' xz.symm yz.symm xy
  · exact mixed xy xz yz
  · exact mixed' xy.symm yz xz
  · exact mixed' xy xz yz
  · exact new tri (is3Clique_iff.mpr ⟨_, _, _, xy, xz, yz, htri⟩)

open Classical in
private theorem plant {W : Type*} [Fintype W] [Nonempty W] (t : ℕ) (F : SimpleGraph W)
    (tf : F.CliqueFree 3) (small : ∀ I : Finset W, F.IsIndepSet (I : Set W) →
      t * I.card ≤ Fintype.card W) (G : SimpleGraph V) (tg : G.CliqueFree 3) (S : Finset V) :
    ∃ K : SimpleGraph V, G ≤ K ∧ K.CliqueFree 3 ∧
      (∀ {u v}, K.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S)) ∧
      ∀ I ⊆ S, K.IsIndepSet (I : Set V) →
        t * I.card ≤ S.card + t * (Fintype.card W * (G.maxDegree + 1) ^ 2) := by
  classical
  by_cases room : Fintype.card W * (G.maxDegree + 1) ^ 2 ≤ S.card
  case neg =>
    refine ⟨G, le_rfl, tg, fun h ↦ Or.inl h, fun I sub _ ↦ ?_⟩
    have le := (Finset.card_le_card sub).trans (Nat.le_of_not_ge room)
    exact (Nat.mul_le_mul_left t le).trans (Nat.le_add_left ..)
  obtain ⟨A, sub, size, far⟩ := separated G _ S room
  let iso := Fintype.equivOfCardEq (α := W) (β := A) (by simp [size])
  let f : W ↪ V := iso.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i : W) : f i ∈ A := (iso i).property
  have range (x : V) : x ∈ Set.range f ↔ x ∈ A := by
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ mem i, fun hx ↦ ⟨iso.symm ⟨x, hx⟩, ?_⟩⟩
    exact congrArg Subtype.val (iso.apply_symm_apply _)
  have decrease : (S \ A).card < S.card := by
    rw [Finset.card_sdiff_of_subset sub]; have := Fintype.card_pos (α := W)
    have := Finset.card_le_card sub; omega
  obtain ⟨K, old, tri, interior, tail⟩ := plant t F tf small G tg (S \ A)
  let P := F.map f
  have ins {u v} (h : P.Adj u v) : u ∈ A ∧ v ∈ A := by
    obtain ⟨i, j, _, rfl, rfl⟩ := (map_adj f F u v).mp h; exact ⟨mem i, mem j⟩
  have untouched {x z} (hx : x ∈ A) (hz : K.Adj x z) : G.Adj x z :=
    (interior hz).resolve_right (fun h ↦ (Finset.mem_sdiff.mp h.1).2 hx)
  have sep (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : x ≠ y) : ¬ Near K x y := by
    rintro (eq | adj | ⟨z, xz, zy⟩)
    · exact ne eq
    · exact far _ hx _ hy ne (.inr (.inl (untouched hx adj)))
    · exact far _ hx _ hy ne (.inr (.inr ⟨z, untouched hx xz, (untouched hy zy.symm).symm⟩))
  refine ⟨K ⊔ P, old.trans le_sup_left, join_block tri (cliqueFree_map_iff.mpr tf) ins sep, ?_, ?_⟩
  · intro u v h; rcases h with h | h
    · exact (interior h).imp_right (fun ⟨hu, hv⟩ ↦
        ⟨(Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hv).1⟩)
    · exact Or.inr ⟨sub (ins h).1, sub (ins h).2⟩
  · intro I hI independent
    let J := I.preimage f f.injective.injOn
    have card : J.card = (I ∩ A).card := by
      rw [Finset.card_preimage]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_inter, range x]
    have indJ : F.IsIndepSet (J : Set W) := by
      intro i hi j hj ne adj
      exact independent (Finset.mem_preimage.mp hi) (Finset.mem_preimage.mp hj)
        (f.injective.ne ne) (Or.inr (map_adj_apply.mpr adj))
    have front := small J indJ; rw [card, ← size] at front
    have back := tail (I \ A) (fun ⦃x⦄ hx ↦ Finset.mem_sdiff.mpr
      ⟨hI (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩) (by
      intro x hx y hy ne adj
      exact independent (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 ne (Or.inl adj))
    have split := Finset.card_sdiff_add_card_inter I A
    have total := Finset.card_sdiff_add_card_eq_card sub
    rw [← split, Nat.mul_add]; omega
termination_by S.card

omit [Fintype V] in
private theorem maximal_diameter {G : SimpleGraph V} (h : Maximal (fun H ↦ H.CliqueFree 3) G)
    (x y : V) (ne : x ≠ y) : G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y := by
  classical
  by_cases adj : G.Adj x y
  · exact Or.inl adj
  obtain ⟨s, hx, hy, cx, cy⟩ := exists_of_maximal_cliqueFree_not_adj h ne adj
  have size := cx.card_eq
  rw [Finset.card_insert_of_notMem hx] at size
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  simp only [Finset.mem_singleton] at hx hy
  exact Or.inr ⟨z, cx.isClique (by simp) (by simp) hx, (cy.isClique (by simp) (by simp) hy).symm⟩

open Classical in
/-- **A finite planting bound for triangle-free diameter-two completions.**
For a natural $t$, let $F$ be a triangle-free graph on $w>0$ vertices such that every
independent set $A$ satisfies $t|A|\le w$. Every finite triangle-free $n$-vertex graph of
maximum degree $D$ has a triangle-free extension of diameter at most two on the same vertices.
Every vertex of the extension has degree $d$ satisfying $td\le n+tw(D+1)^2$.

Source: N. Alon, [*Triangle-free graphs of diameter 2*, proof of Theorem 1.2, pp. 2–3](https://web.math.princeton.edu/~nalon/PDFS/remark1901.pdf#page=2),
uses the independence number to bound degrees in a maximal triangle-free extension. The finite
bound in terms of an auxiliary graph $F$ is not stated there and is proved here. -/
theorem exists_completion_degree_bound {W : Type*} [Fintype W] [Nonempty W] (t : ℕ)
    (F : SimpleGraph W) (tf : F.CliqueFree 3)
    (small : ∀ I : Finset W, F.IsIndepSet (I : Set W) → t * I.card ≤ Fintype.card W)
    (G : SimpleGraph V) (tg : G.CliqueFree 3) : ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧
      ∀ v, t * H.degree v ≤ Fintype.card V + t * (Fintype.card W * (G.maxDegree + 1) ^ 2) := by
  classical
  obtain ⟨K, gk, tk, _, bound⟩ := plant t F tf small G tg Finset.univ
  obtain ⟨H, kh, maximal⟩ :=
    Finite.exists_le_maximal (p := fun H : SimpleGraph V ↦ H.CliqueFree 3) tk
  refine ⟨H, gk.trans kh, maximal.1, maximal_diameter maximal, fun v ↦ ?_⟩
  have indN : K.IsIndepSet (H.neighborFinset v : Set V) := by
    rw [H.coe_neighborFinset]
    intro x hx y hy ne kxy
    exact H.isIndepSet_neighborSet_of_triangleFree maximal.1 v hx hy ne (kh kxy)
  simpa only [card_neighborFinset_eq_degree, Finset.card_univ] using
    bound (H.neighborFinset v) (Finset.subset_univ _) indN

open Filter
open MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromaticWanted

open Classical in
/-- **Sparse triangle-free graphs admit a diameter-two extension with few edges.**
For every $\varepsilon>0$ there is $\delta>0$ such that, for all sufficiently large $n$,
every triangle-free graph on $n$ vertices of maximum degree at most $\delta\sqrt n$ has a
triangle-free supergraph on the same vertices of diameter at most two and at most
$\varepsilon n^2$ edges in total.

Source: N. Alon, [*Triangle-free graphs of diameter 2*, Theorem 1.2 and its proof, pp. 1–3](https://web.math.princeton.edu/~nalon/PDFS/remark1901.pdf#page=1).
The proof there bounds the total edge count of the final graph. Only the qualitative
fixed-$\varepsilon$ conclusion is asserted here. -/
theorem exists_sparse_completion (ε : ℝ) (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → (G.maxDegree : ℝ) ≤ δ * Real.sqrt n →
      ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.CliqueFree 3 ∧
        (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧
        (H.edgeSet.ncard : ℝ) ≤ ε * n ^ 2 := by
  classical
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε)
  have tpos : 0 < t := by exact_mod_cast (div_pos zero_lt_one hε).trans ht
  obtain ⟨W, fW, F, tf, ratio⟩ := exists_triangleFree_independence_ratio t
  have wpos : 0 < Fintype.card W := by simpa using ratio ∅ (by simp)
  let _ : Nonempty W := Fintype.card_pos_iff.mp wpos
  let L := t * Fintype.card W
  let b := 2 * L
  have Lpos : 0 < L := Nat.mul_pos tpos wpos
  have bpos : (0 : ℝ) < b := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) Lpos
  refine ⟨1 / b, by positivity, Filter.eventually_atTop.mpr ⟨b ^ 2, ?_⟩⟩
  intro n hn G tg degree
  have bs : (b : ℝ) ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt (show ((b : ℝ) ^ 2) ≤ (n : ℝ) by exact_mod_cast hn)
    simpa using this
  have scaled : (b : ℝ) * G.maxDegree ≤ Real.sqrt n := by
    calc _ ≤ (b : ℝ) * ((1 / b) * Real.sqrt n) := by gcongr
         _ = _ := by field_simp
  have s : (b : ℝ) * (G.maxDegree + 1) ≤ 2 * Real.sqrt n := by linarith
  have sq := pow_le_pow_left₀ (by positivity) s 2
  have room : L * (G.maxDegree + 1) ^ 2 ≤ n := by
    have lb : (1 : ℝ) ≤ L := by exact_mod_cast Lpos
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at sq
    have b2 : (4 : ℝ) * L ≤ (b : ℝ) ^ 2 := by
      dsimp [b]; push_cast; nlinarith [sq_nonneg ((L : ℝ) - 1)]
    have le := mul_le_mul_of_nonneg_right b2 (sq_nonneg ((G.maxDegree : ℝ) + 1))
    exact_mod_cast (show (L : ℝ) * (G.maxDegree + 1 : ℝ) ^ 2 ≤ n by linarith)
  obtain ⟨H, gh, th, diam, degrees⟩ := exists_completion_degree_bound t F tf
    (fun I hi ↦ (ratio I hi).le) G tg
  refine ⟨H, gh, th, diam, ?_⟩
  have cap (v : Fin n) : t * H.degree v ≤ 2 * n := by
    have hv := degrees v; rw [Fintype.card_fin, ← Nat.mul_assoc] at hv
    change t * H.degree v ≤ n + L * _ at hv; omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ cap v)
  rw [← Finset.mul_sum, H.sum_degrees_eq_twice_card_edges] at total
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have edges : t * H.edgeSet.ncard ≤ n ^ 2 := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]; nlinarith
  have edgesR : (t : ℝ) * H.edgeSet.ncard ≤ n ^ 2 := by exact_mod_cast edges
  have htR : 0 < (t : ℝ) := by exact_mod_cast tpos
  calc _ ≤ (n : ℝ) ^ 2 / t := (le_div_iff₀ htR).mpr (by linarith)
       _ ≤ _ := by rw [div_eq_inv_mul]; gcongr; rw [inv_le_comm₀ htR hε, ← one_div]; exact ht.le

/-- **Triangle-free diameter completion cost.** For a natural number $r$ and a graph $G$ on
`Fin n`, the least number of edges whose addition to $G$ gives a triangle-free graph $H$ with
extended diameter `SimpleGraph.ediam H` at most $r$ (a disconnected graph has infinite extended
diameter, and the graph on the empty vertex type, $n=0$, has extended diameter $0$). If no such
completion exists, for instance when $G$ contains a triangle, the value is $0$, the infimum of
the empty set of natural numbers. -/
noncomputable def diameterCompletionCost {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧
    (H \ G).edgeSet.ncard = k}

-- Extended diameter at most two means adjacency or a common neighbour for distinct vertices.
private theorem ediam_le_two_iff {W : Type*} {H : SimpleGraph W} :
    H.ediam ≤ 2 ↔ ∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y := by
  rw [ediam_le_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [← not_lt, two_lt_edist_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_commonNeighbors, not_and, not_forall, not_not, ne_eq]
  constructor
  · intro h hxy
    by_cases hadj : H.Adj x y
    · exact Or.inl hadj
    · obtain ⟨z, hxz, hyz⟩ := h hxy hadj
      exact Or.inr ⟨z, hxz, hyz.symm⟩
  · intro h hxy hadj
    rcases h hxy with h | ⟨z, hxz, hzy⟩
    · exact absurd h hadj
    · exact ⟨z, hxz, hzy.symm⟩

end SimpleGraph.TriangleFreeCompletion

namespace MathlibExt.GraphTheory.TriangleFreeDiameterTwoCompletionErdosProblem134Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #134, https://www.erdosproblems.com/134 (status PROVED
(LEAN)). UnsolvedMath record UM-30006735 (`EP-134`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Diameter `2` is written as: distinct vertices are adjacent or have a common neighbour (for
triangle-free graphs on `n ≥ 3` vertices this is diameter exactly `2`). Compared with the
formal-conjectures statement `ErdosProblems/134.lean` (equivalent; no code imported).
-/

open Filter

/-- Erdős Problem 134: for all `ε, δ > 0` and all large `n`, every triangle-free graph `G` on `n`
vertices with maximum degree `< n^{1/2 - ε}` extends, by adding at most `δ n²` edges, to a
triangle-free graph in which any two distinct vertices are adjacent or have a common neighbour
(diameter at most `2`). -/
def triangleFreeDiameterTwoCompletion : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    (∀ v, ((G.neighborSet v).ncard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) →
      ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.CliqueFree 3 ∧
        (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧
        ((H.edgeSet \ G.edgeSet).ncard : ℝ) ≤ δ * (n : ℝ) ^ 2

/--
Resolved true: Alon proved (Theorem 1.2, abstract: any `0 < ε < 1/6`) that a triangle-free graph on
`n` vertices with maximum degree `< n^{1/2 - ε}` can be made triangle-free of diameter `2` by adding
fewer than `3 n^{2 - ε}` edges, which is at most `δ n²` for large `n`; for `ε ≥ 1/6` apply it with a
smaller exponent. erdosproblems.com/134 lists the problem as proved, and plby/lean-proofs has a
formal proof of formal-conjectures' `erdos_134`. Source: T. F. Bloom, Erdős Problems, Problem #134,
https://www.erdosproblems.com/134 (status PROVED (LEAN)); resolution: N. Alon, note on Erdős Problem
134, https://web.math.princeton.edu/~nalon/PDFS/remark1901.pdf, Theorem 1.2: a triangle-free graph
on n vertices with maximum degree at most c(n) √n, for c(n) in a range that contains n^{-ε} for
every 0 < ε < 1/6 and n large, becomes triangle-free of diameter 2 after adding at most 2.5 c(n) n²
edges (abstract: fewer than 3 n^{2-ε} edges); erdosproblems.com/134,
https://web.math.princeton.edu/~nalon/PDFS/remark1901.pdf.
-/
theorem triangleFreeDiameterTwoCompletion_holds : triangleFreeDiameterTwoCompletion := by
  classical
  intro ε η hε hη
  obtain ⟨δ, hδ, h⟩ := SimpleGraph.TriangleFreeCompletion.exists_sparse_completion η hη
  have powers : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [h, powers.eventually_ge_atTop (1 / δ), eventually_ge_atTop 1]
    with n hn hp npos
  intro G tri deg
  have pos : 0 < (n : ℝ) := by exact_mod_cast npos
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp npos
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have scale : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ δ * Real.sqrt n := by
    rw [Real.rpow_sub pos, ← Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos pos ε)).mpr
    have prod := (div_le_iff₀ hδ).mp hp
    nlinarith [mul_le_mul_of_nonneg_left prod (Real.sqrt_nonneg (n : ℝ))]
  have d := (deg v).le.trans scale; rw [G.ncard_neighborSet, ← hv] at d
  obtain ⟨H, gh, th, diam, cap⟩ := hn G tri d
  refine ⟨H, gh, th, diam, ?_⟩
  exact (show ((H.edgeSet \ G.edgeSet).ncard : ℝ) ≤ H.edgeSet.ncard by
    exact_mod_cast Set.ncard_le_ncard
      (Set.sdiff_subset (s := H.edgeSet) (t := G.edgeSet))).trans cap

end MathlibExt.GraphTheory.TriangleFreeDiameterTwoCompletionErdosProblem134Wanted

namespace MathlibExt.GraphTheory.TriangleFreeDiameterTwoCompletionErdosProblem618Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #618, https://www.erdosproblems.com/618 (status PROVED
(LEAN)). UnsolvedMath record UM-30006954 (`EP-618`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Diameter `2` is read as diameter at most `2` (any two distinct vertices adjacent or with a common
neighbour). The `o(·)` statement is stated uniformly: for every `ε > 0` there is `δ > 0` such that
for all large `n` every triangle-free `G` on `n` vertices with maximum degree at most `δ √n` has
`h₂(G) ≤ ε n²`; this is equivalent to the statement for sequences of graphs with maximum degree
`o(√n)`, the form of the formal-conjectures statement `ErdosProblems/618.lean` (no code imported).
-/

/-- `h₂(G)`: the radius-`2` case of the shared cost
`SimpleGraph.TriangleFreeCompletion.diameterCompletionCost`, that is, the least number of edges
whose addition to `G` gives a triangle-free graph of extended diameter at most `2`. By
`diameterTwoCompletionCost_eq_sInf`, this means that any two distinct vertices are adjacent or
have a common neighbour. If no such completion exists (for instance, when `G` contains a
triangle) the value is `0`, the infimum of the empty set, not the cost of a zero-edge
completion. -/
noncomputable def diameterTwoCompletionCost {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  SimpleGraph.TriangleFreeCompletion.diameterCompletionCost 2 G

/-- **Diameter-two completion cost by common neighbours.** For a graph `G` on `Fin n`,
`diameterTwoCompletionCost G` is the infimum of the numbers of edges of `H` not in `G`, over
triangle-free graphs `H` containing `G` in which any two distinct vertices are adjacent or have
a common neighbour; the infimum of the empty set is `0`. -/
theorem diameterTwoCompletionCost_eq_sInf {n : ℕ} (G : SimpleGraph (Fin n)) :
    diameterTwoCompletionCost G = sInf {k | ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧
      (H \ G).edgeSet.ncard = k} := by
  unfold diameterTwoCompletionCost SimpleGraph.TriangleFreeCompletion.diameterCompletionCost
  simp_rw [Nat.cast_ofNat, SimpleGraph.TriangleFreeCompletion.ediam_le_two_iff]

open Classical in
/-- Erdős Problem 618 (Erdős, Gyárfás and Ruszinkó): if a triangle-free graph `G` on `n` vertices
has maximum degree `o(n^{1/2})` then `h₂(G) = o(n²)`; uniformly: for every `ε > 0` there is
`δ > 0` such that for all large `n`, maximum degree at most `δ √n` forces `h₂(G) ≤ ε n²`. -/
def diameterTwoCompletionSubquadratic : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 → (G.maxDegree : ℝ) ≤ δ * Real.sqrt n →
      (diameterTwoCompletionCost G : ℝ) ≤ ε * n ^ 2

/--
Resolved true: Alon (Problems and results in Extremal Combinatorics – V, Theorem 3.2 in the
preprint cited below; also Theorem 1.2 of his note Triangle-free graphs of diameter 2) proved that
a triangle-free graph on `n` vertices with maximum degree at most `c √n` can be made triangle-free
of diameter `2` by adding at most `2.5 c n²` edges, for `n` large and every fixed `c` with
`0 < c ≤ 1/10`; take `c = min(ε / 2.5, 1/10)`. erdosproblems.com/618 lists the problem as proved
(Lean). Source: T. F. Bloom, Erdős Problems, Problem #618, https://www.erdosproblems.com/618
(status PROVED (LEAN)); resolution: N. Alon, Problems and results in Extremal Combinatorics – V,
preprint, https://web.math.princeton.edu/~nalon/PDFS/sum280.pdf, Theorem 3.2: a triangle-free
graph on n vertices with maximum degree at most c √n becomes triangle-free of diameter 2 after
adding at most 2.5 c n² edges, for n large and 0 < c ≤ 1/10; see also N. Alon, Triangle-free
graphs of diameter 2, note (Princeton), Theorem 1.2,
https://web.math.princeton.edu/~nalon/PDFS/remark1901.pdf; erdosproblems.com/618: Alon's note
solves the problem (essentially identical to Problem 134); formal proof: plby/lean-proofs at
commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, src/latest/ErdosProblems/Erdos618.lean, line 47
(`erdos_618`).
-/
theorem diameterTwoCompletionSubquadratic_holds : diameterTwoCompletionSubquadratic := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := SimpleGraph.TriangleFreeCompletion.exists_sparse_completion ε hε
  refine ⟨δ, hδ, ?_⟩; filter_upwards [h] with n hn
  intro G tri deg; obtain ⟨H, gh, th, diam, cap⟩ := hn G tri deg
  have cost : diameterTwoCompletionCost G ≤ (H \ G).edgeSet.ncard := by
    rw [diameterTwoCompletionCost_eq_sInf]
    exact Nat.sInf_le (s := {k | ∃ H : SimpleGraph (Fin n), G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧ (H \ G).edgeSet.ncard = k})
      ⟨H, gh, th, diam, rfl⟩
  have le : (H \ G).edgeSet.ncard ≤ H.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_sdiff]
    exact Set.ncard_le_ncard (Set.sdiff_subset (s := H.edgeSet) (t := G.edgeSet))
  exact (show (diameterTwoCompletionCost G : ℝ) ≤ H.edgeSet.ncard by
    exact_mod_cast cost.trans le).trans cap

end MathlibExt.GraphTheory.TriangleFreeDiameterTwoCompletionErdosProblem618Wanted
