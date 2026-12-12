/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import MathlibExt.Combinatorics.SimpleGraph.HallTutteMatchings

/-!
# Tools for vertex absorption

Combinatorial tools for Section 7 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698). The absorption lemmas extend $k$ edge-disjoint matchings $N_1, \dots, N_k$
of a linear multi-hypergraph one at a time by matchings $N_i^{\mathrm{abs}}$ of a graph $R$;
the edges used for $N_1^{\mathrm{abs}}, \dots, N_{i-1}^{\mathrm{abs}}$ form a graph of maximum
degree less than $k$, which the $i$-th step avoids.

## Main results

* `exists_pairwise_disjoint_of_step`: the one-by-one construction of pairwise disjoint matchings.
* `exists_injective_mem_of_le_card`: distinct representatives from sets of size at least $k$.
* `exists_matchingSystem_extension`: turning absorbing matchings into extensions $N_i'$ of the
  matchings $N_i$ of a linear multi-hypergraph.
* `perfectCoverage_of_sdiff_eq_empty`, `nearlyPerfectCoverage_of_sdiff_subset`: coverage from
  the uncovered parts of $U$.
* `exists_matching_covering_of_upperDensity`: a matching covering one side of a bipartite
  subgraph of $R$ avoiding a forbidden graph (from Observation 7.8).
* `exists_perfect_matching_of_upperReg`: a perfect matching of $R[X]$ avoiding a forbidden graph
  (from Observation 7.9).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Neighbourhoods in graphs -/

/-- **Degree and neighbourhood.** In a graph $G$ (every edge has two vertices),
$d_G(v) \le |N_G(v)|$. -/
theorem degree_le_card_nbr [Fintype V] {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    (v : V) : degree G v ≤ (nbr G v).card := by
  unfold degree
  calc (G.filter fun e => v ∈ e).card
      ≤ ((nbr G v).image fun u => ({u, v} : Finset V)).card := by
        apply card_le_card
        intro e he
        rw [mem_filter] at he
        obtain ⟨heG, hve⟩ := he
        obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 (hG _ heG)
        rw [mem_image]
        rcases mem_insert.1 hve with h | h
        · refine ⟨y, ?_, ?_⟩
          · rw [mem_nbr, h, pair_comm]
            exact heG
          · rw [h, pair_comm]
        · rw [mem_singleton] at h
          refine ⟨x, ?_, ?_⟩
          · rw [mem_nbr, h]
            exact heG
          · rw [h]
    _ ≤ _ := card_image_le

/-- **Forbidden edges at a vertex.** For a graph $R$, the number of $w \in N_R(u) \cap Y$ with
$uw \in F$ is at most $d_F(u)$. -/
theorem card_filter_mem_le_degree [Fintype V] {R : Finset (Finset V)}
    (hR : ∀ e ∈ R, e.card = 2) (F : Finset (Finset V)) (u : V) (Y : Finset V) :
    ((nbr R u ∩ Y).filter fun w => ({w, u} : Finset V) ∈ F).card ≤ degree F u := by
  unfold degree
  refine card_le_card_of_injOn (fun w => ({w, u} : Finset V)) ?_ ?_
  · intro w hw
    rw [mem_coe, mem_filter] at hw ⊢
    exact ⟨hw.2, by simp⟩
  · intro w hw w' hw' hww'
    rw [mem_coe, mem_filter, mem_inter, mem_nbr] at hw hw'
    have hw2 : w ≠ u := by
      intro h
      have := hR _ hw.1.1
      rw [h] at this
      simp at this
    have : w ∈ ({w', u} : Finset V) := by
      rw [← show ({w, u} : Finset V) = {w', u} from hww']
      simp
    rcases mem_insert.1 this with h | h
    · exact h
    · exact absurd (mem_singleton.1 h) hw2

/-- **Available neighbours.** For a graph $R$ and a forbidden graph $F$,
$|\{w \in N_R(u) \cap Y : uw \notin F\}| \ge |N_R(u) \cap Y| - d_F(u)$. -/
theorem card_nbr_inter_sub_degree_le [Fintype V] {R : Finset (Finset V)}
    (hR : ∀ e ∈ R, e.card = 2) (F : Finset (Finset V)) (u : V) (Y : Finset V) :
    ((nbr R u ∩ Y).card : ℝ) - degree F u ≤
      ((nbr R u ∩ Y).filter fun w => ({w, u} : Finset V) ∉ F).card := by
  have h1 := card_filter_add_card_filter_not (s := nbr R u ∩ Y)
    (fun w => ({w, u} : Finset V) ∈ F)
  have h2 := card_filter_mem_le_degree hR F u Y
  have h3 : ((nbr R u ∩ Y).card : ℝ) =
      ((nbr R u ∩ Y).filter fun w => ({w, u} : Finset V) ∈ F).card +
        ((nbr R u ∩ Y).filter fun w => ({w, u} : Finset V) ∉ F).card := by
    exact_mod_cast h1.symm
  have h4 : (((nbr R u ∩ Y).filter fun w => ({w, u} : Finset V) ∈ F).card : ℝ) ≤
      degree F u := by exact_mod_cast h2
  linarith

/-- **Neighbours inside a set.** If $|N| \ge a$ then $|N \cap Y| \ge a - (n - |Y|)$, where
$n = |V|$. -/
theorem sub_le_card_inter [Fintype V] {N : Finset V} {a : ℝ} (h : a ≤ N.card) (Y : Finset V) :
    a - (Fintype.card V - Y.card) ≤ (N ∩ Y).card := by
  have h1 := card_inter_add_card_sdiff N Y
  have h2 := card_sdiff_add_card N Y
  have h3 := card_le_univ (N ∪ Y)
  have h4 : ((N ∩ Y).card : ℝ) + (N \ Y).card = N.card := by exact_mod_cast h1
  have h5 : ((N \ Y).card : ℝ) + Y.card ≤ Fintype.card V := by
    have : (N \ Y).card + Y.card ≤ Fintype.card V := by rw [h2]; exact h3
    exact_mod_cast this
  linarith

/-- **Neighbours outside a set.** If $|N| \ge a$ then $|N \setminus Y| \ge a - |Y|$. -/
theorem sub_le_card_sdiff {N : Finset V} {a : ℝ} (h : a ≤ N.card) (Y : Finset V) :
    a - Y.card ≤ (N \ Y).card := by
  have h1 := card_inter_add_card_sdiff N Y
  have h2 : (N ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  have h4 : ((N ∩ Y).card : ℝ) + (N \ Y).card = N.card := by exact_mod_cast h1
  have h5 : ((N ∩ Y).card : ℝ) ≤ Y.card := by exact_mod_cast h2
  linarith

/-- **Edges between two sets.** $e_G(S, T) \le |S||T|$. -/
theorem eBetween_le_mul (G : Finset (Finset V)) (S T : Finset V) :
    eBetween G S T ≤ S.card * T.card := by
  unfold eBetween
  exact (card_filter_le _ _).trans (card_product S T).le

/-- **Upper regularity of a subgraph.** If $R \subseteq G$ is upper $(\rho, \xi, G)$-regular with
$\rho \ge 0$, then $e_R(S, T) \le (\rho + \xi)|S||T|$ for disjoint $S, T$ with
$|S|, |T| \ge \xi n$. -/
theorem eBetween_le_of_isUpperReg [Fintype V] {R G : Finset (Finset V)} {ρ ξ : ℝ}
    (hRG : R ⊆ G) (h : IsUpperReg R G ρ ξ) (hρ : 0 ≤ ρ) {S T : Finset V} (hST : Disjoint S T)
    (hS : ξ * Fintype.card V ≤ S.card) (hT : ξ * Fintype.card V ≤ T.card) :
    (eBetween R S T : ℝ) ≤ (ρ + ξ) * S.card * T.card := by
  have h1 := h S T hST hS hT
  rw [inter_eq_right.2 hRG] at h1
  have h2 : (eBetween G S T : ℝ) ≤ S.card * T.card := by exact_mod_cast eBetween_le_mul G S T
  have h3 := mul_le_mul_of_nonneg_left h2 hρ
  nlinarith

/-! ### Building pairwise disjoint matchings one by one -/

/-- **A matching meets each vertex at most once.** If $M$ is a matching, at most one edge of $M$
contains $v$. -/
theorem IsMatchingFam.degree_le_one {M : Finset (Finset V)} (hM : IsMatchingFam id M) (v : V) :
    degree M v ≤ 1 := by
  unfold degree
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  by_contra hab
  have := hM (mem_coe.2 ha.1) (mem_coe.2 hb.1) hab
  exact disjoint_left.1 this ha.2 hb.2

/-- **One-by-one construction.** Let $P_1, \dots, P_k$ be properties of matchings. If for each
$i$ and every graph $F$ of maximum degree at most $k$ some matching $M$ with $P_i(M)$ avoids
$F$, then there are pairwise disjoint $M_1, \dots, M_k$ with $P_i(M_i)$ for all $i$. -/
theorem exists_pairwise_disjoint_of_step {k : ℕ} (P : Fin k → Finset (Finset V) → Prop)
    (hP : ∀ i M, P i M → IsMatchingFam id M)
    (step : ∀ i (F : Finset (Finset V)), (∀ v, degree F v ≤ k) → ∃ M, P i M ∧ Disjoint M F) :
    ∃ M : Fin k → Finset (Finset V), (∀ i, P i (M i)) ∧
      Pairwise fun i j => Disjoint (M i) (M j) := by
  have key : ∀ ℓ ≤ k, ∃ M : Fin k → Finset (Finset V), (∀ i : Fin k, i.val < ℓ → P i (M i)) ∧
      (∀ i : Fin k, ℓ ≤ i.val → M i = ∅) ∧ Pairwise fun i j => Disjoint (M i) (M j) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl,
        fun _ _ _ => disjoint_empty_left _⟩
    | succ ℓ ih =>
      intro hℓ
      obtain ⟨M, hMP, hM0, hMd⟩ := ih (Nat.le_of_succ_le hℓ)
      set F := (univ : Finset (Fin k)).biUnion M with hF
      have hdeg : ∀ v, degree F v ≤ k := by
        intro v
        unfold degree
        rw [hF, filter_biUnion]
        refine (card_biUnion_le_card_mul _ _ 1 fun i _ => ?_).trans (by simp)
        by_cases hi : i.val < ℓ
        · exact (hP i _ (hMP i hi)).degree_le_one v
        · rw [hM0 i (by omega)]
          simp
      obtain ⟨M', hM'P, hM'F⟩ := step ⟨ℓ, hℓ⟩ F hdeg
      refine ⟨fun i => if i = ⟨ℓ, hℓ⟩ then M' else M i, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h : i = ⟨ℓ, hℓ⟩
        · subst h
          dsimp only
          rw [ite_eq_left rfl]
          exact hM'P
        · dsimp only
          rw [ite_eq_right h]
          have : i.val ≠ ℓ := fun h' => h (Fin.ext h')
          exact hMP i (by omega)
      · intro i hi
        have h : i ≠ ⟨ℓ, hℓ⟩ := fun h' => by
          have : i.val = ℓ := Fin.ext_iff.1 h'
          omega
        dsimp only
        rw [ite_eq_right h]
        exact hM0 i (by omega)
      · intro i j hij
        have hsub : ∀ j, M j ⊆ F := fun j => subset_biUnion_of_mem M (mem_univ j)
        by_cases hi : i = ⟨ℓ, hℓ⟩ <;> by_cases hj : j = ⟨ℓ, hℓ⟩
        · exact absurd (hi.trans hj.symm) hij
        · dsimp only
          rw [ite_eq_left hi, ite_eq_right hj]
          exact hM'F.mono_right (hsub j)
        · dsimp only
          rw [ite_eq_right hi, ite_eq_left hj]
          exact (hM'F.mono_right (hsub i)).symm
        · dsimp only
          rw [ite_eq_right hi, ite_eq_right hj]
          exact hMd hij
  obtain ⟨M, hMP, -, hMd⟩ := key k le_rfl
  exact ⟨M, fun i => hMP i i.isLt, hMd⟩

omit [DecidableEq V] in
/-- **Distinct representatives.** If each of $T_1, \dots, T_k$ has at least $k$ elements, there
are distinct $u_1, \dots, u_k$ with $u_i \in T_i$. -/
theorem exists_injective_mem_of_le_card {k : ℕ} (T : Fin k → Finset V)
    (hT : ∀ i, k ≤ (T i).card) : ∃ u : Fin k → V, Function.Injective u ∧ ∀ i, u i ∈ T i := by
  classical
  refine (all_card_le_biUnion_card_iff_exists_injective T).1 fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  calc s.card ≤ Fintype.card (Fin k) := card_le_univ s
    _ = k := Fintype.card_fin k
    _ ≤ (T i).card := hT i
    _ ≤ _ := card_le_card (subset_biUnion_of_mem T hi)

/-! ### Extending matchings of a multi-hypergraph -/

variable {ι : Type*}

/-- **Extensions from absorbing matchings.** Let $(E, s)$ be a linear multi-hypergraph,
$R \subseteq H^{(2)}$, and $N_1, \dots, N_k$ edge-disjoint matchings with no edge in $R$. If
$M_1, \dots, M_k \subseteq R$ are pairwise disjoint matchings with $V(M_i) \cap V(N_i) =
\emptyset$, then $N_i' = N_i \cup \{j \in s : E_j \in M_i\}$ are edge-disjoint matchings,
$N_i \subseteq N_i'$, every new edge of $N_i'$ lies in $M_i$, and $V(N_i') = V(N_i) \cup
V(M_i)$. -/
theorem exists_matchingSystem_extension [DecidableEq ι] {E : ι → Finset V} {s : Finset ι}
    (hlin : IsLinearFam E s) {R : Finset (Finset V)} (hR : R ⊆ twoEdges E s) {k : ℕ}
    {N : Fin k → Finset ι} (hN : IsMatchingSystem E s N) (hNR : ∀ i, ∀ j ∈ N i, E j ∉ R)
    (M : Fin k → Finset (Finset V)) (hMR : ∀ i, M i ⊆ R) (hMm : ∀ i, IsMatchingFam id (M i))
    (hMd : ∀ i, Disjoint (covered id (M i)) (covered E (N i)))
    (hMp : Pairwise fun i j => Disjoint (M i) (M j)) :
    ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
      (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ M i) ∧
      ∀ i, covered E (N' i) = covered E (N i) ∪ covered id (M i) := by
  have hcard : ∀ i, ∀ e ∈ M i, e.card = 2 := fun i e he =>
    card_eq_two_of_mem_twoEdges (hR (hMR i he))
  refine ⟨fun i => N i ∪ s.filter fun j => E j ∈ M i, ⟨fun c => ⟨?_, ?_⟩, ?_⟩, fun i => ⟨?_, ?_⟩,
    fun i => ?_⟩
  · exact union_subset (hN.1 c).1 (filter_subset _ _)
  · intro a ha b hb hab
    rw [mem_coe, mem_union, mem_filter] at ha hb
    change Disjoint (E a) (E b)
    rcases ha with ha | ⟨has, haM⟩ <;> rcases hb with hb | ⟨hbs, hbM⟩
    · exact (hN.1 c).2 (mem_coe.2 ha) (mem_coe.2 hb) hab
    · have h1 : E a ⊆ covered E (N c) := subset_biUnion_of_mem (s := N c) E ha
      have h2 : E b ⊆ covered id (M c) := subset_biUnion_of_mem (s := M c) id hbM
      exact (hMd c).symm.mono h1 h2
    · have h1 : E a ⊆ covered id (M c) := subset_biUnion_of_mem (s := M c) id haM
      have h2 : E b ⊆ covered E (N c) := subset_biUnion_of_mem (s := N c) E hb
      exact (hMd c).mono h1 h2
    · have hne : E a ≠ E b := fun h =>
        hab (hlin.eq_of_eq has hbs h (hcard c _ haM).ge)
      exact hMm c (mem_coe.2 haM) (mem_coe.2 hbM) hne
  · intro c d hcd
    rw [disjoint_left]
    intro j hjc hjd
    rw [mem_union, mem_filter] at hjc hjd
    rcases hjc with hjc | ⟨-, hjc⟩ <;> rcases hjd with hjd | ⟨-, hjd⟩
    · exact disjoint_left.1 (hN.2 hcd) hjc hjd
    · exact hNR c j hjc (hMR d hjd)
    · exact hNR d j hjd (hMR c hjc)
    · exact disjoint_left.1 (hMp hcd) hjc hjd
  · exact subset_union_left
  · intro j hj
    rw [mem_sdiff, mem_union, mem_filter] at hj
    rcases hj.1 with h | h
    · exact absurd h hj.2
    · exact h.2
  · ext v
    simp only [mem_covered, mem_union, mem_filter, id]
    constructor
    · rintro ⟨j, hj | ⟨-, hjM⟩, hv⟩
      · exact Or.inl ⟨j, hj, hv⟩
      · exact Or.inr ⟨E j, hjM, hv⟩
    · rintro (⟨j, hj, hv⟩ | ⟨e, heM, hv⟩)
      · exact ⟨j, Or.inl hj, hv⟩
      · obtain ⟨j, hjs, -, rfl⟩ := mem_twoEdges.1 (hR (hMR i heM))
        exact ⟨j, Or.inr ⟨hjs, heM⟩, hv⟩

/-- **Perfect coverage from empty defects.** If $U \subseteq V(N_i')$ for all $i$ in the form
$U \setminus V(N_i') = \emptyset$, then $(N_i')$ has perfect coverage of $U$. -/
theorem perfectCoverage_of_sdiff_eq_empty {κ : Type*} {E : ι → Finset V} {N' : κ → Finset ι}
    {U : Finset V} (h : ∀ i, U \ covered E (N' i) ⊆ ∅) : PerfectCoverage E N' U :=
  fun i => sdiff_eq_empty_iff_subset.1 (subset_empty.1 (h i))

/-- **Nearly-perfect coverage from distinct defects.** If $u_1, \dots, u_k \in S$ are distinct and
$U \setminus V(N_i') \subseteq \{u_i\}$ for all $i$, then $(N_i')$ has nearly-perfect coverage of
$U$ with defects in $S$. -/
theorem nearlyPerfectCoverage_of_sdiff_subset {k : ℕ} {E : ι → Finset V}
    {N' : Fin k → Finset ι} {U S : Finset V} (u : Fin k → V) (hu : Function.Injective u)
    (huS : ∀ i, u i ∈ S) (h : ∀ i, U \ covered E (N' i) ⊆ {u i}) :
    NearlyPerfectCoverage E N' U S := by
  refine ⟨fun x hx => card_le_one.2 fun a ha b hb => hu ?_, fun c => ⟨?_, ?_⟩⟩
  · rw [mem_filter] at ha hb
    have h1 := mem_singleton.1 (h a (mem_sdiff.2 ⟨hx, ha.2⟩))
    have h2 := mem_singleton.1 (h b (mem_sdiff.2 ⟨hx, hb.2⟩))
    rw [← h1, ← h2]
  · exact (card_le_card (h c)).trans (card_singleton _).le
  · exact (h c).trans (singleton_subset_iff.2 (huS c))

/-! ### Matchings in subgraphs of $R$ avoiding a forbidden graph -/

/-- **Covering one side of a bipartite subgraph of $R$** (from Observation 7.8). Let $R$ be a
graph, $F$ a forbidden graph and $A, B$ disjoint. Suppose every $a \in A$ has at least $D$
neighbours $b \in B$ with $ab \in R \setminus F$, that $e_R(S, T) \le \lambda |S||T|$ for all
$S \subseteq A$, $T \subseteq B$ with $|S|, |T| \ge t$, and that $t \le D$, $\lambda \ge 0$,
$\lambda |A| < D$. Then there is a matching $M \subseteq R \setminus F$ with
$A \subseteq V(M) \subseteq A \cup B$. -/
theorem exists_matching_covering_of_upperDensity [Fintype V] {R : Finset (Finset V)}
    (F : Finset (Finset V)) {A B : Finset V} (hAB : Disjoint A B) {D t lam : ℝ}
    (hdeg : ∀ a ∈ A, D ≤ ((nbr R a ∩ B).filter fun b => ({b, a} : Finset V) ∉ F).card)
    (ht : t ≤ D) (hlam0 : 0 ≤ lam) (hlam : lam * A.card < D)
    (hreg : ∀ S ⊆ A, ∀ T ⊆ B, t ≤ S.card → t ≤ T.card →
      (eBetween R S T : ℝ) ≤ lam * S.card * T.card) :
    ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ A ⊆ covered id M ∧ covered id M ⊆ A ∪ B := by
  classical
  let r : V → V → Prop := fun a b => ({b, a} : Finset V) ∈ R ∧ ({b, a} : Finset V) ∉ F
  have hr : ∀ a b, r a b ↔ (({b, a} : Finset V) ∈ R ∧ ({b, a} : Finset V) ∉ F) :=
    fun _ _ => Iff.rfl
  have hfilt : ∀ a, B.filter (r a) = (nbr R a ∩ B).filter fun b => ({b, a} : Finset V) ∉ F := by
    intro a
    ext b
    simp only [r, mem_filter, mem_inter, mem_nbr]
    tauto
  obtain ⟨f, hf, hfB⟩ := MathlibExt.Combinatorics.Matching.exists_injective_of_upperDensity r A B
    D t lam (fun a ha => by rw [hfilt a]; exact hdeg a ha) ht hlam0 hlam (by
      intro S hS T hT hSt hTt
      refine le_trans ?_ (hreg S hS T hT hSt hTt)
      have : (Rel.interedges r S T).card ≤ eBetween R S T := by
        unfold eBetween
        apply card_le_card
        intro p hp
        rw [Rel.mem_interedges_iff] at hp
        rw [mem_filter, mem_product]
        refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
        rw [pair_comm]
        exact ((hr _ _).1 hp.2.2).1
      exact_mod_cast this)
  refine ⟨A.attach.image fun a => ({a.1, f a} : Finset V), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    rw [pair_comm]
    exact ((hr _ _).1 (hfB a).2).1
  · rw [disjoint_left]
    intro e he heF
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    rw [pair_comm] at heF
    exact ((hr _ _).1 (hfB a).2).2 heF
  · intro e he e' he' hee'
    rw [mem_coe] at he he'
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    obtain ⟨b, -, rfl⟩ := mem_image.1 he'
    have hab : a ≠ b := fun h => hee' (by rw [h])
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hfab : f a ≠ f b := fun h => hab (hf h)
    have haB : ∀ c : A, c.1 ∉ B := fun c hc => disjoint_left.1 hAB c.2 hc
    change Disjoint ({a.1, f a} : Finset V) {b.1, f b}
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hab' h
    · exact haB a (by rw [h]; exact (hfB b).1)
    · exact haB b (by rw [← h]; exact (hfB a).1)
    · exact hfab h
  · intro a ha
    rw [mem_covered]
    exact ⟨{a, f ⟨a, ha⟩}, mem_image.2 ⟨⟨a, ha⟩, mem_attach _ _, rfl⟩, by simp⟩
  · intro x hx
    rw [mem_covered] at hx
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    simp only [id, mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact mem_union_left _ a.2
    · exact mem_union_right _ (hfB a).1

/-- **A perfect matching of $R[X]$ avoiding a forbidden graph** (from Observation 7.9). Let $R$
be a graph, $F$ a forbidden graph and $X$ a set of even size $m$ with $0 < \xi$,
$12 \xi \le \rho$ and $64 \le \rho^2 m$. If every $x \in X$ has at least $3 \rho m / 4$
neighbours $y \in X$ with $xy \in R \setminus F$, and $e_R(S, T) \le (\rho + \xi)|S||T|$ for all
disjoint $S, T \subseteq X$ with $|S|, |T| \ge \xi m$, then there is a matching
$M \subseteq R \setminus F$ with $V(M) = X$. -/
theorem exists_perfect_matching_of_upperReg [Fintype V] {R : Finset (Finset V)}
    (hR2 : ∀ e ∈ R, e.card = 2) (F : Finset (Finset V)) {X : Finset V} {ρ ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ : 12 * ξ ≤ ρ)
    (hm : 64 ≤ ρ ^ 2 * X.card) (heven : Even X.card)
    (hdeg : ∀ x ∈ X, 3 * ρ * X.card / 4 ≤
      ((nbr R x ∩ X).filter fun y => ({y, x} : Finset V) ∉ F).card)
    (hreg : ∀ S ⊆ X, ∀ T ⊆ X, Disjoint S T → ξ * X.card ≤ S.card → ξ * X.card ≤ T.card →
      (eBetween R S T : ℝ) ≤ (ρ + ξ) * S.card * T.card) :
    ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ covered id M = X := by
  classical
  let G : SimpleGraph X :=
    { Adj := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset V) ∈ R ∧ ({x.1, y.1} : Finset V) ∉ F
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2.1,
        by rw [pair_comm]; exact h.2.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hGadj : ∀ x y : X, G.Adj x y →
      x ≠ y ∧ ({x.1, y.1} : Finset V) ∈ R ∧ ({x.1, y.1} : Finset V) ∉ F := fun _ _ h => h
  have hGadj' : ∀ x y : X,
      (x ≠ y ∧ ({x.1, y.1} : Finset V) ∈ R ∧ ({x.1, y.1} : Finset V) ∉ F) → G.Adj x y :=
    fun _ _ h => h
  have hcardX : Fintype.card X = X.card := Fintype.card_coe X
  obtain ⟨Mg, hMg⟩ := MathlibExt.Combinatorics.Matching.exists_isPerfectMatching_of_isUpperRegular
    G ρ ξ hξ0 hξ (by rw [hcardX]; exact hm) (by rw [hcardX]; exact heven) (by
      intro v
      rw [hcardX, ← G.card_neighborFinset_eq_degree v]
      refine le_trans (hdeg v.1 v.2) ?_
      have hsub : ((nbr R v.1 ∩ X).filter fun y => ({y, v.1} : Finset V) ∉ F) ⊆
          (G.neighborFinset v).map (Function.Embedding.subtype _) := by
        intro y hy
        rw [mem_filter, mem_inter, mem_nbr] at hy
        rw [mem_map]
        refine ⟨⟨y, hy.1.2⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine hGadj' _ _ ⟨fun h => ?_, by rw [pair_comm]; exact hy.1.1,
          by rw [pair_comm]; exact hy.2⟩
        have h' : v.1 = y := by rw [h]
        have := hR2 _ hy.1.1
        rw [h'] at this
        simp at this
      have := card_le_card hsub
      rw [card_map] at this
      exact_mod_cast this) (by
      intro S T hST hS hT
      rw [hcardX] at hS hT
      have h1 := hreg (S.map (Function.Embedding.subtype _)) (by
          intro x hx
          obtain ⟨y, -, rfl⟩ := mem_map.1 hx
          exact y.2) (T.map (Function.Embedding.subtype _)) (by
          intro x hx
          obtain ⟨y, -, rfl⟩ := mem_map.1 hx
          exact y.2) ((disjoint_map _).2 hST) (by rw [card_map]; exact hS)
        (by rw [card_map]; exact hT)
      rw [card_map, card_map] at h1
      refine le_trans ?_ h1
      have : (G.interedges S T).card ≤
          eBetween R (S.map (Function.Embedding.subtype _))
            (T.map (Function.Embedding.subtype _)) := by
        unfold eBetween
        refine card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
        · intro p hp
          rw [mem_coe] at hp
          rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at hp
          rw [mem_coe, mem_filter, mem_product, mem_map, mem_map]
          exact ⟨⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2.1, rfl⟩⟩, (hGadj _ _ hp.2.2).2.1⟩
        · intro p _ q _ hpq
          simp only [Prod.mk.injEq] at hpq
          exact Prod.ext (Subtype.ext hpq.1) (Subtype.ext hpq.2)
      exact_mod_cast this)
  have hp := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hMg
  choose p hp1 using fun v => (hp v).exists
  have hpp : ∀ x, p (p x) = x := fun x => (hp (p x)).unique (hp1 (p x)) (hp1 x).symm
  have hadj : ∀ x, x ≠ p x ∧ ({x.1, (p x).1} : Finset V) ∈ R ∧
      ({x.1, (p x).1} : Finset V) ∉ F := fun x => hGadj _ _ (Mg.adj_sub (hp1 x))
  have hsame : ∀ x : X, ∀ z ∈ ({x.1, (p x).1} : Finset V), ∃ w : X, w.1 = z ∧
      ({x.1, (p x).1} : Finset V) = {w.1, (p w).1} := by
    intro x z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨x, rfl, rfl⟩
    · refine ⟨p x, rfl, ?_⟩
      rw [hpp x, pair_comm]
  refine ⟨(univ : Finset X).image fun x => ({x.1, (p x).1} : Finset V), ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact (hadj x).2.1
  · rw [disjoint_left]
    intro e he heF
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact (hadj x).2.2 heF
  · intro e he e' he' hee'
    rw [mem_coe] at he he'
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    obtain ⟨y, -, rfl⟩ := mem_image.1 he'
    change Disjoint ({x.1, (p x).1} : Finset V) {y.1, (p y).1}
    rw [disjoint_left]
    intro z hzx hzy
    obtain ⟨w, hw, hxw⟩ := hsame x z hzx
    obtain ⟨w', hw', hyw'⟩ := hsame y z hzy
    have : w = w' := Subtype.ext (hw.trans hw'.symm)
    exact hee' (by rw [hxw, hyw', this])
  · ext v
    simp only [mem_covered, mem_image, mem_univ, true_and, id]
    constructor
    · rintro ⟨e, ⟨x, rfl⟩, hv⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact (p x).2
    · intro hv
      exact ⟨_, ⟨⟨v, hv⟩, rfl⟩, by simp⟩

/-! ### Absorbers, typicality and pseudorandomness -/

/-- **Edges between two sets are monotone.** If $G \subseteq G'$ then
$e_G(S, T) \le e_{G'}(S, T)$. -/
theorem eBetween_mono_graph {G G' : Finset (Finset V)} (h : G ⊆ G') (S T : Finset V) :
    eBetween G S T ≤ eBetween G' S T := by
  unfold eBetween
  apply card_le_card
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2⟩

/-- **Neighbourhoods in $G'$.** For $u \in U$, $N_{G'}(u) = N_G(u)$. -/
theorem nbr_nearFullGraph [Fintype V] {E : ι → Finset V} {s : Finset ι} {ε : ℝ} {u : V}
    (hu : u ∈ nearFullVerts E s ε) : nbr (nearFullGraph E s ε) u = nbr (twoEdges E s) u := by
  ext w
  simp only [mem_nbr, nearFullGraph, mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, ⟨u, mem_inter.2 ⟨by simp, hu⟩⟩⟩⟩

/-- **Degrees of vertices in $U$.** For $u \in U$, $|N_G(u)| \ge (1 - \varepsilon) n$. -/
theorem le_card_nbr_twoEdges [Fintype V] {E : ι → Finset V} {s : Finset ι} {ε : ℝ} {u : V}
    (hu : u ∈ nearFullVerts E s ε) :
    (1 - ε) * Fintype.card V ≤ (nbr (twoEdges E s) u).card := by
  unfold nearFullVerts at hu
  have h1 := mem_highDeg.1 hu
  have h2 := degree_le_card_nbr (G := twoEdges E s)
    (fun e he => card_eq_two_of_mem_twoEdges he) u
  exact h1.trans (by exact_mod_cast h2)

/-- **Edges of an absorber are graph edges.** Every edge of an absorber has two vertices. -/
theorem IsAbsorber.card_eq_two [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε) :
    ∀ e ∈ R, e.card = 2 := by
  intro e he
  have := h.1 he
  unfold nearFullGraph at this
  exact card_eq_two_of_mem_twoEdges (mem_filter.1 this).1

/-- **Typicality inside a set.** If $R$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for
$\mathcal V \ni X$ and $u \in U$, then $|N_R(u) \cap X| \ge \rho |N_G(u) \cap X| - \gamma n$. -/
theorem IsAbsorber.le_card_nbr_inter [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε) {X : Finset V}
    (hX : X ∈ 𝒱) {u : V} (hu : u ∈ nearFullVerts E s ε) :
    ρ * (nbr (twoEdges E s) u ∩ X).card - γ * Fintype.card V ≤ (nbr R u ∩ X).card := by
  have h1 := (h.2.1 X hX u).1
  rw [nbr_nearFullGraph hu] at h1
  linarith [(abs_le.1 h1).1]

/-- **Typicality outside a set.** If $R$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for
$\mathcal V \ni X$ and $u \in U$, then $|N_R(u) \setminus X| \ge
\rho |N_G(u) \setminus X| - \gamma n$. -/
theorem IsAbsorber.le_card_nbr_sdiff [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε) {X : Finset V}
    (hX : X ∈ 𝒱) {u : V} (hu : u ∈ nearFullVerts E s ε) :
    ρ * (nbr (twoEdges E s) u \ X).card - γ * Fintype.card V ≤ (nbr R u \ X).card := by
  have h1 := (h.2.1 X hX u).2
  rw [nbr_nearFullGraph hu] at h1
  linarith [(abs_le.1 h1).1]

/-- **Pseudorandomness bounds.** If $M$ is $(\gamma, \kappa)$-pseudorandom with respect to a
family containing $S$, then $\gamma |S| - \kappa n \le |S \setminus V(M)| \le
\gamma |S| + \kappa n$. -/
theorem IsPseudorandom.bounds [Fintype V] {E : ι → Finset V} {M : Finset ι}
    {Fam : Finset (Finset V)} {γ κ : ℝ} (h : IsPseudorandom E M Fam γ κ) {S : Finset V}
    (hS : S ∈ Fam) :
    γ * S.card - κ * Fintype.card V ≤ (S \ covered E M).card ∧
      ((S \ covered E M).card : ℝ) ≤ γ * S.card + κ * Fintype.card V := by
  have := abs_le.1 (h S hS)
  constructor <;> linarith [this.1, this.2]

/-- $N_R(u) \cap U$ belongs to $\mathcal F(R) \cup \{U, S\}$ for $u \in U$. -/
theorem nbr_inter_mem_family [Fintype V] {R : Finset (Finset V)} {U : Finset V}
    (S : Finset V) {u : V} (hu : u ∈ U) :
    nbr R u ∩ U ∈ insert U (insert S (absorptionFamily R U)) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem (fun u => nbr R u ∩ U) hu)))

/-- $N_R(u) \setminus U$ belongs to $\mathcal F(R) \cup \{U, S\}$ for $u \in U$. -/
theorem nbr_sdiff_mem_family [Fintype V] {R : Finset (Finset V)} {U : Finset V}
    (S : Finset V) {u : V} (hu : u ∈ U) :
    nbr R u \ U ∈ insert U (insert S (absorptionFamily R U)) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
    (mem_image_of_mem (fun u => nbr R u \ U) hu)))

/-- **Losing at most one vertex.** If $X \subseteq Y$ then
$|N \cap Y| \le |N \cap X| + |Y \setminus X|$. -/
theorem card_inter_le_card_inter_add (N : Finset V) {X Y : Finset V} :
    (N ∩ Y).card ≤ (N ∩ X).card + (Y \ X).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  rw [mem_inter] at hx
  by_cases h : x ∈ X
  · exact mem_union_left _ (mem_inter.2 ⟨hx.1, h⟩)
  · exact mem_union_right _ (mem_sdiff.2 ⟨hx.2, h⟩)

/-- **Removing a vertex from an odd set.** If $|Y|$ is odd and $w \in Y$, then
$|Y \setminus \{w\}|$ is even. -/
theorem even_card_erase_of_not_even {Y : Finset V} {w : V} (hw : w ∈ Y) (h : ¬ Even Y.card) :
    Even (Y.erase w).card := by
  rw [card_erase_of_mem hw]
  obtain ⟨c, hc⟩ : ∃ c, Y.card = c + 1 := ⟨Y.card - 1, by
    have := card_pos.2 ⟨w, hw⟩
    omega⟩
  rw [hc, Nat.even_add_one, not_not] at h
  rw [hc, Nat.add_sub_cancel]
  exact h

/-- **Covering one side with an absorber** (Observation 7.8 for absorbers). If $R$ is a
$(\rho, \gamma, \xi, \varepsilon)$-absorber, $A \subseteq U$, $B$ is disjoint from $U$, every
$a \in A$ has at least $D$ neighbours $b \in B$ with $ab \in R \setminus F$, $\xi n \le D$ and
$(\rho + \xi)|A| < D$, then a matching $M \subseteq R \setminus F$ satisfies
$A \subseteq V(M) \subseteq A \cup B$. -/
theorem exists_matching_covering_of_isAbsorber [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε) (hρ : 0 ≤ ρ)
    (hξ : 0 ≤ ξ) (F : Finset (Finset V)) {A B : Finset V} (hA : A ⊆ nearFullVerts E s ε)
    (hB : Disjoint B (nearFullVerts E s ε)) {D : ℝ}
    (hdeg : ∀ a ∈ A, D ≤ ((nbr R a ∩ B).filter fun b => ({b, a} : Finset V) ∉ F).card)
    (ht : ξ * Fintype.card V ≤ D) (hlam : (ρ + ξ) * A.card < D) :
    ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ A ⊆ covered id M ∧ covered id M ⊆ A ∪ B := by
  have hAB : Disjoint A B := (hB.mono_right hA).symm
  exact exists_matching_covering_of_upperDensity F hAB hdeg ht (by linarith) hlam
    fun S hS T hT hSt hTt => eBetween_le_of_isUpperReg h.1 h.2.2 hρ (hAB.mono hS hT) hSt hTt

/-- **A perfect matching with an absorber** (Observation 7.9 for absorbers). If $R$ is a
$(\rho, \gamma, \xi, \varepsilon)$-absorber, $X$ has even size $m > 0$ with
$12 \xi n / m \le \rho$ and $64 \le \rho^2 m$, and every $x \in X$ has at least $3 \rho m / 4$
neighbours $y \in X$ with $xy \in R \setminus F$, then a matching $M \subseteq R \setminus F$
satisfies $V(M) = X$. -/
theorem exists_perfect_matching_of_isAbsorber [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε) (hρ : 0 ≤ ρ)
    (hξ0 : 0 < ξ) (F : Finset (Finset V)) {X : Finset V} (hX : 0 < X.card)
    (hξ : 12 * (ξ * Fintype.card V / X.card) ≤ ρ) (hm : 64 ≤ ρ ^ 2 * X.card)
    (heven : Even X.card)
    (hdeg : ∀ x ∈ X, 3 * ρ * X.card / 4 ≤
      ((nbr R x ∩ X).filter fun y => ({y, x} : Finset V) ∉ F).card) :
    ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ covered id M = X := by
  have hXr : (0 : ℝ) < X.card := by exact_mod_cast hX
  have hn : (X.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ X
  have hξ' : ξ ≤ ξ * Fintype.card V / X.card := by
    rw [le_div_iff₀ hXr]
    exact mul_le_mul_of_nonneg_left hn hξ0.le
  refine exists_perfect_matching_of_upperReg h.card_eq_two F
    (div_pos (mul_pos hξ0 (lt_of_lt_of_le hXr hn)) hXr) hξ hm heven hdeg ?_
  intro S _ T _ hST hSc hTc
  rw [div_mul_cancel₀ _ hXr.ne'] at hSc hTc
  have h1 := eBetween_le_of_isUpperReg h.1 h.2.2 hρ hST hSc hTc
  have h2 : (ρ + ξ) * S.card * T.card ≤
      (ρ + ξ * Fintype.card V / X.card) * S.card * T.card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  linarith

/-- **Extensions from one-by-one steps.** Let $(E, s)$ be a linear multi-hypergraph,
$R \subseteq H^{(2)}$ and $N_1, \dots, N_k$ edge-disjoint matchings with no edge in $R$.
Suppose that for each $i$ and every graph $F$ of maximum degree at most $k$ there is a matching
$M \subseteq R \setminus F$ with $V(M) \cap V(N_i) = \emptyset$ and
$U \setminus (V(N_i) \cup V(M)) \subseteq D_i$. Then there are edge-disjoint matchings
$N_i' \supseteq N_i$ with $N_i' \setminus N_i \subseteq R$ and
$U \setminus V(N_i') \subseteq D_i$. -/
theorem exists_extension_of_step [DecidableEq ι] {E : ι → Finset V} {s : Finset ι}
    (hlin : IsLinearFam E s) {R : Finset (Finset V)} (hR : R ⊆ twoEdges E s) {k : ℕ}
    {N : Fin k → Finset ι} (hN : IsMatchingSystem E s N) (hNR : ∀ i, ∀ j ∈ N i, E j ∉ R)
    (U : Finset V) (D : Fin k → Finset V)
    (step : ∀ i (F : Finset (Finset V)), (∀ v, degree F v ≤ k) → ∃ M ⊆ R, Disjoint M F ∧
      IsMatchingFam id M ∧ Disjoint (covered id M) (covered E (N i)) ∧
      U \ (covered E (N i) ∪ covered id M) ⊆ D i) :
    ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
      (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧ ∀ i, U \ covered E (N' i) ⊆ D i := by
  obtain ⟨M, hMP, hMd⟩ := exists_pairwise_disjoint_of_step
    (fun i M => M ⊆ R ∧ IsMatchingFam id M ∧ Disjoint (covered id M) (covered E (N i)) ∧
      U \ (covered E (N i) ∪ covered id M) ⊆ D i)
    (fun _ _ h => h.2.1) (fun i F hF => by
      obtain ⟨M, hMR, hMF, hMm, hMd, hMD⟩ := step i F hF
      exact ⟨M, ⟨hMR, hMm, hMd, hMD⟩, hMF⟩)
  obtain ⟨N', hN', hsub, hcov⟩ := exists_matchingSystem_extension hlin hR hN hNR M
    (fun i => (hMP i).1) (fun i => (hMP i).2.1) (fun i => (hMP i).2.2.1) hMd
  refine ⟨N', hN', fun i => ⟨(hsub i).1, fun j hj => (hMP i).1 ((hsub i).2 j hj)⟩, fun i => ?_⟩
  rw [hcov i]
  exact (hMP i).2.2.2

/-- **Vertex set of a matching with one more edge.** $V(M \cup \{e\}) = e \cup V(M)$. -/
theorem covered_id_insert (e : Finset V) (M : Finset (Finset V)) :
    covered id (insert e M) = e ∪ covered id M := by
  unfold covered
  rw [biUnion_insert]
  rfl

/-- **Adding a disjoint edge to a matching.** If $M$ is a matching and $e$ is disjoint from
$V(M)$, then $M \cup \{e\}$ is a matching. -/
theorem IsMatchingFam.insert_of_disjoint {M : Finset (Finset V)} (hM : IsMatchingFam id M)
    {e : Finset V} (he : Disjoint e (covered id M)) : IsMatchingFam id (insert e M) := by
  unfold IsMatchingFam at hM ⊢
  rw [coe_insert]
  refine hM.insert fun f hf _ => ?_
  exact he.mono_right (subset_biUnion_of_mem (s := M) id (mem_coe.1 hf))

end MathlibExt.Combinatorics.LinearHypergraph
