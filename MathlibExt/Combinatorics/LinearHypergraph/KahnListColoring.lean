/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import MathlibExt.Combinatorics.LinearHypergraph.KahnListColoring.Basic
public import MathlibExt.Combinatorics.LinearHypergraph.KahnListColoring.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kahn's list edge colouring theorem for $D \ge \sqrt n$

This file proves Theorem 4.6′, the case $D \ge \sqrt n$ of Theorem 4.6 of D. Y. Kang, T. Kelly,
D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of
Math. 198 (2023), 537–618 (arXiv:2101.04698), which is Kahn's list edge colouring theorem
(J. Kahn, *Asymptotically good list-colorings*, J. Combin. Theory Ser. A 73 (1996), 1–59
(not read; unverified)). It
is derived from the paper's Corollary 4.3 (sparsified pseudorandom matchings) and an
exact-degree variant of its Lemma 4.4 (embedding into a regular uniform hypergraph).

Let $H$ be a linear hypergraph on $n$ vertices with $\Delta(H) \le D$, $D \ge \sqrt n$, and edges
of at most $r$ vertices; let $C$ be a set of at least $(1 + \alpha) D$ colours and $C(e)$ a set of
at most $\alpha D / 2$ forbidden colours for each edge $e$. The proof:

1. Shrinks $C$ to $\lceil (1 + \alpha) D \rceil \le 3D$ colours.
2. Splits the colours as $C_1 \sqcup C_2$ so that every edge keeps at least $D$ allowed colours
   in $C_1$ and at least $\alpha D / 16$ in $C_2$. The split is the set of vertices left
   uncovered by a pseudorandom matching of the complete graph on $C$ (Corollary 4.3 with
   $r = 2$), tested on the sets $C \setminus C(e)$.
3. Gives every edge $e$ a list $L(e)$ of $D$ allowed colours of $C_1$ and finds a matching in the
   auxiliary hypergraph of `listAuxEdge`, embedded by Lemma 4.4 into an $(r+1)$-uniform
   $D$-regular linear hypergraph (Corollary 4.3 with $r + 1$). It colours all but
   $(\gamma + 4\kappa) D + D^{1/20}$ of the edges at every vertex.
4. Colours the remaining edges greedily from their allowed colours in $C_2$.

## Main results

* `thm_4_6w`: Theorem 4.6′, `Cor43Statement → Thm46wStatement`.

The colour split of step 2 and the partial colouring of step 3 are the private lemmas
`eventually_exists_pseudorandomSubset` and `eventually_exists_partialListColoring`.

The argument needs $D \ge v(H_{\mathrm{aux}})^{1/100}$, where the auxiliary hypergraph has at
least $n$ vertices; it therefore does not give Theorem 4.6 in full, where $n$ is
unbounded in terms of $D$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset

/-- **A pseudorandom set of colours** (from Corollary 4.3 of Kang–Kelly–Kühn–Methuku–Osthus
applied to a complete graph). Assume Corollary 4.3 and let $\kappa, \gamma \in (0, 1)$. For every
sufficiently large $c$, every type $C$ with $c$ elements and every set $\mathcal S$ of at most
$c^4$ subsets of $C$, there is $C_1 \subseteq C$ with
$\bigl||S \setminus C_1| - \gamma |S|\bigr| \le 4 \kappa |S|$ for every $S \in \mathcal S$ with
$|S| \ge (c - 1)^{1/20}$. -/
private theorem eventually_exists_pseudorandomSubset (h43 : Cor43Statement) {κ γ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ c in atTop, ∀ (C : Type) [Fintype C] [DecidableEq C], Fintype.card C = c →
    ∀ 𝒮 : Finset (Finset C), (#𝒮 : ℝ) ≤ (c : ℝ) ^ 4 → ∃ C₁ : Finset C, ∀ S ∈ 𝒮,
      ((c : ℝ) - 1) ^ (1 / 20 : ℝ) ≤ #S → |(#(S \ C₁) : ℝ) - γ * #S| ≤ 4 * κ * #S := by
  filter_upwards [h43 2 le_rfl κ hκ γ hγ, eventually_ge_atTop 8] with c hc hc8 C _ _ hC 𝒮 h𝒮
  have hc8' : (8 : ℝ) ≤ c := by exact_mod_cast hc8
  have hpow : (c : ℝ) ^ (1 / 100 : ℝ) ≤ (c : ℝ) - 1 := by
    have h1 : (c : ℝ) ≤ ((c : ℝ) - 1) ^ 100 := by
      have h2 : (c : ℝ) ≤ ((c : ℝ) - 1) ^ 2 := by nlinarith
      exact h2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    simpa using rpow_one_div_le_of_le_pow (k := 100) (by norm_num) (by linarith) (by linarith) h1
  have hdeg : ∀ x : C, |(degree ((univ : Finset C).powersetCard 2) x : ℝ) - ((c : ℝ) - 1)| ≤
      κ * ((c : ℝ) - 1) := by
    intro x
    rw [degree_powersetCard_two, hC, Nat.cast_sub (by omega), Nat.cast_one, sub_self, abs_zero]
    exact mul_nonneg hκ.1.le (by linarith)
  obtain ⟨M, -, -, hM⟩ := hc C hC ((univ : Finset C).powersetCard 2) ((c : ℝ) - 1)
    (isLinear_powersetCard_two C) (fun e he => (mem_powersetCard.1 he).2) hpow hdeg 𝒮
    (h𝒮.trans (pow_le_rpow_two_mul_log hc8' le_rfl))
  exact ⟨M.biUnion id, hM⟩

/-- **Partial list edge colouring from a pseudorandom matching** (Kang–Kelly–Kühn–Methuku–Osthus,
proof of Theorem 4.6′). Assume Corollary 4.3, let $r \ge 2$ and $\kappa, \gamma \in (0, 1)$. For
every sufficiently large $n$ the following holds. Let $H$ be a linear hypergraph on $n$ vertices
with edges of at most $r$ vertices and $\Delta(H) \le D$, where $20 (r + 2)^3 \le D$ and
$n \le D^2$. Let $C$ be a nonempty set of at most $3D$ colours, and give every edge $e$ a list
$L(e) \subseteq C$ of exactly $D$ colours. Then there are $H_c \subseteq H$ and a proper edge
colouring $\varphi$ of $H_c$ with $\varphi(e) \in L(e)$ for $e \in H_c$, such that every vertex
lies in at most $(\gamma + 4 \kappa) D + D^{1/20}$ edges of $H \setminus H_c$. -/
private theorem eventually_exists_partialListColoring (h43 : Cor43Statement) {r : ℕ} (hr : 2 ≤ r)
    {κ γ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (H : Finset (Finset V)) (D : ℕ), IsLinear H → (∀ e ∈ H, #e ≤ r) →
      20 * (r + 2) ^ 3 ≤ D → n ≤ D ^ 2 → (∀ v, degree H v ≤ D) →
    ∀ (C : Type) [Fintype C] [DecidableEq C] [Nonempty C], Fintype.card C ≤ 3 * D →
    ∀ L : Finset V → Finset C, (∀ e ∈ H, #(L e) = D) →
    ∃ Hc ⊆ H, ∃ φ : Finset V → C, IsProperEdgeColoring Hc φ ∧ (∀ e ∈ Hc, φ e ∈ L e) ∧
      ∀ v, (#((H \ Hc).filter fun e => v ∈ e) : ℝ) ≤
        (γ + 4 * κ) * D + (D : ℝ) ^ (1 / 20 : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h43 (r + 1) (by omega) κ hκ γ hγ)
  filter_upwards [eventually_ge_atTop (max N 8)] with n hn V _ _ hV H D hlin hrH hD20 hnD hdeg
    C _ _ _ hCD L hL
  classical
  have hpow3 : 1 ≤ (r + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hD1 : 1 ≤ D := le_trans (by linarith) hD20
  -- the auxiliary hypergraph and its embedding into a regular uniform hypergraph
  have hlinE : IsLinearFam (listAuxEdge H C) (listAuxIndex H C L) :=
    isLinearFam_listAuxEdge hlin _
  have hcardE : ∀ i ∈ listAuxIndex H C L,
      1 ≤ #(listAuxEdge H C i) ∧ #(listAuxEdge H C i) ≤ r + 1 := fun i _ =>
    ⟨one_le_card_listAuxEdge i,
      (card_listAuxEdge_le i).trans (Nat.add_le_add_right (hrH _ i.1.2) 1)⟩
  have hdegE : ∀ x, mdegree (listAuxEdge H C) (listAuxIndex H C L) x ≤ D := by
    rintro (e | ⟨v, d⟩)
    · rw [mdegree_inl_listAuxEdge]
      exact (hL e.1 e.2).le
    · exact (mdegree_inr_listAuxEdge_le L v d).trans (hdeg v)
  obtain ⟨W, iW, iWd, emb, Hu, tr, hlinU, hunif, hdegU, hinj, htr, -, hcardW⟩ :=
    UniformEmbedding.lemma44Statement_holds (r + 1) (by omega) D hD1 (listAuxEdge H C)
      (listAuxIndex H C L) hlinE hcardE hdegE
  -- size of the auxiliary vertex set
  have hHcard : #H ≤ 1 + n * D := by
    have := card_le_one_add_card_mul H D hdeg
    rwa [hV] at this
  have hX : Fintype.card (H ⊕ (V × C)) ≤ 5 * D ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hV]
    have h1 : n * Fintype.card C ≤ D ^ 2 * (3 * D) := Nat.mul_le_mul hnD hCD
    have h2 : n * D ≤ D ^ 2 * D := Nat.mul_le_mul hnD le_rfl
    have h3 : 1 ≤ D ^ 3 := Nat.one_le_pow _ _ hD1
    have h4 : D ^ 2 * D = D ^ 3 := by ring
    have h5 : D ^ 2 * (3 * D) = 3 * D ^ 3 := by ring
    linarith
  have hWcard : Fintype.card W ≤ D ^ 100 := by
    have hA : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hB : 1 + (r + 1) * D ≤ (r + 2) * D := by nlinarith
    calc Fintype.card W
        ≤ 4 * (r + 1) ^ 2 * D ^ 2 * (Fintype.card (H ⊕ (V × C)) +
            (r + 1) * Fintype.card (H ⊕ (V × C)) * D) := hcardW
      _ ≤ 4 * (r + 1) ^ 2 * D ^ 2 * (5 * D ^ 3 + (r + 1) * (5 * D ^ 3) * D) := by gcongr
      _ = 20 * (r + 1) ^ 2 * D ^ 5 * (1 + (r + 1) * D) := by ring
      _ ≤ 20 * (r + 2) ^ 2 * D ^ 5 * ((r + 2) * D) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hA) le_rfl) hB
      _ = 20 * (r + 2) ^ 3 * D ^ 6 := by ring
      _ ≤ D * D ^ 6 := Nat.mul_le_mul hD20 le_rfl
      _ = D ^ 7 := by ring
      _ ≤ D ^ 100 := Nat.pow_le_pow_right hD1 (by norm_num)
  have hnW : n ≤ Fintype.card W := by
    calc n = Fintype.card V := hV.symm
      _ ≤ Fintype.card V * Fintype.card C := Nat.le_mul_of_pos_right _ Fintype.card_pos
      _ = Fintype.card (V × C) := (Fintype.card_prod V C).symm
      _ ≤ Fintype.card (H ⊕ (V × C)) :=
          Fintype.card_le_of_embedding ⟨Sum.inr, Sum.inr_injective⟩
      _ ≤ Fintype.card W := Fintype.card_le_of_embedding emb
  have hNW : N ≤ Fintype.card W := (le_max_left N 8).trans (hn.trans hnW)
  have hW8 : (8 : ℝ) ≤ Fintype.card W := by exact_mod_cast (le_max_right N 8).trans (hn.trans hnW)
  -- hypotheses of Corollary 4.3 for the uniform hypergraph
  have hpow : (Fintype.card W : ℝ) ^ (1 / 100 : ℝ) ≤ D := by
    have h1 : (Fintype.card W : ℝ) ≤ (D : ℝ) ^ 100 := by exact_mod_cast hWcard
    simpa using rpow_one_div_le_of_le_pow (k := 100) (by norm_num) (Nat.cast_nonneg _)
      (Nat.cast_nonneg D) h1
  have hdegR : ∀ w, |(degree Hu w : ℝ) - D| ≤ κ * D := by
    intro w
    rw [hdegU w, sub_self, abs_zero]
    exact mul_nonneg hκ.1.le (Nat.cast_nonneg D)
  have hF : (#((univ : Finset V).image (listAuxStar emb)) : ℝ) ≤
      (Fintype.card W : ℝ) ^ (2 * Real.log (Fintype.card W)) := by
    have h1 : #((univ : Finset V).image (listAuxStar emb)) ≤ Fintype.card W :=
      card_image_le.trans (by rw [card_univ, hV]; exact hnW)
    calc (#((univ : Finset V).image (listAuxStar emb)) : ℝ) ≤ (Fintype.card W : ℝ) := by
          exact_mod_cast h1
      _ = (Fintype.card W : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_rpow_two_mul_log hW8 (by norm_num)
  obtain ⟨M, hMH, hMdisj, hMcov⟩ := hN (Fintype.card W) hNW W rfl Hu (D : ℝ) hlinU hunif hpow
    hdegR _ hF
  -- vertices of an auxiliary edge are in its image
  have hmem : ∀ i ∈ listAuxIndex H C L, ∀ x, x ∈ listAuxEdge H C i → emb x ∈ tr i := by
    intro i hi x hx
    have h := (htr i hi).2
    rw [← h] at hx
    unfold UErestrict at hx
    exact (mem_filter.1 hx).2
  -- an edge vertex covered by the matching is covered by one of its own auxiliary edges
  have hkey : ∀ e : H, emb (Sum.inl e) ∈ M.biUnion id → ∃ c ∈ L e.1, tr (e, c) ∈ M := by
    intro e he
    obtain ⟨f, hfM, hef⟩ := mem_biUnion.1 he
    have hidx : ∀ c ∈ L e.1, (e, c) ∈ listAuxIndex H C L := fun c hc => mem_listAuxIndex.2 hc
    have hsub : (L e.1).image (fun c => tr (e, c)) ⊆ Hu.filter fun g => emb (Sum.inl e) ∈ g := by
      intro g hg
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hg
      exact mem_filter.2 ⟨(htr _ (hidx c hc)).1,
        hmem _ (hidx c hc) _ (inl_mem_listAuxEdge.2 rfl)⟩
    have hcardT : #((L e.1).image fun c => tr (e, c)) = D := by
      rw [card_image_of_injOn, hL e.1 e.2]
      intro c hc c' hc' h
      exact (Prod.mk.inj (hinj (hidx c hc) (hidx c' hc') h)).2
    have heq := eq_of_subset_of_card_le hsub (by rw [hcardT]; exact (hdegU _).le)
    have hf : f ∈ Hu.filter fun g => emb (Sum.inl e) ∈ g := mem_filter.2 ⟨hMH hfM, hef⟩
    rw [← heq] at hf
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hf
    exact ⟨c, hc, hfM⟩
  -- the colouring read off the matching
  have hφex : ∀ e : Finset V, ∃ c : C, (∃ he : e ∈ H, ∃ c' ∈ L e, tr (⟨e, he⟩, c') ∈ M) →
      c ∈ L e ∧ ∀ he : e ∈ H, tr (⟨e, he⟩, c) ∈ M := by
    intro e
    by_cases h : ∃ he : e ∈ H, ∃ c' ∈ L e, tr (⟨e, he⟩, c') ∈ M
    · obtain ⟨he, c, hc, hm⟩ := h
      exact ⟨c, fun _ => ⟨hc, fun _ => hm⟩⟩
    · exact ⟨Classical.arbitrary C, fun h' => absurd h' h⟩
  choose φ hφ using hφex
  refine ⟨H.filter fun e => ∃ he : e ∈ H, ∃ c' ∈ L e, tr (⟨e, he⟩, c') ∈ M, filter_subset _ _,
    φ, ?_, ?_, ?_⟩
  · intro e he f hf hef hint hφef
    obtain ⟨heH, hcole⟩ := mem_filter.1 he
    obtain ⟨hfH, hcolf⟩ := mem_filter.1 hf
    obtain ⟨hφeL, hφeM⟩ := hφ e hcole
    obtain ⟨hφfL, hφfM⟩ := hφ f hcolf
    obtain ⟨v, hv⟩ := hint
    rw [mem_inter] at hv
    have hie : ((⟨e, heH⟩ : H), φ e) ∈ listAuxIndex H C L := mem_listAuxIndex.2 hφeL
    have hif : ((⟨f, hfH⟩ : H), φ f) ∈ listAuxIndex H C L := mem_listAuxIndex.2 hφfL
    have h1 : emb (Sum.inr (v, φ e)) ∈ tr (⟨e, heH⟩, φ e) :=
      hmem _ hie _ (inr_mem_listAuxEdge.2 ⟨hv.1, rfl⟩)
    have h2 : emb (Sum.inr (v, φ e)) ∈ tr (⟨f, hfH⟩, φ f) :=
      hmem _ hif _ (inr_mem_listAuxEdge.2 ⟨hv.2, hφef⟩)
    have hne : tr (⟨e, heH⟩, φ e) ≠ tr (⟨f, hfH⟩, φ f) := by
      intro h
      exact hef (congrArg Subtype.val (Prod.mk.inj (hinj hie hif h)).1)
    exact disjoint_left.1 (hMdisj (mem_coe.2 (hφeM heH)) (mem_coe.2 (hφfM hfH)) hne) h1 h2
  · intro e he
    exact (hφ e (mem_filter.1 he).2).1
  · intro v
    have hsub2 : #(((H \ H.filter fun e => ∃ he : e ∈ H, ∃ c' ∈ L e, tr (⟨e, he⟩, c') ∈ M).filter
        fun e => v ∈ e)) ≤ #(listAuxStar emb v \ M.biUnion id) := by
      refine card_le_card_of_injOn (fun e => if he : e ∈ H then emb (Sum.inl ⟨e, he⟩)
        else emb (Sum.inr (v, Classical.arbitrary C))) ?_ ?_
      · intro e he
        obtain ⟨heH', hve⟩ := mem_filter.1 (mem_coe.1 he)
        obtain ⟨heH, heHc⟩ := Finset.mem_sdiff.1 heH'
        simp only [heH, ↓reduceDIte]
        rw [mem_coe, Finset.mem_sdiff]
        refine ⟨mem_listAuxStar hve, fun hcov => heHc ?_⟩
        obtain ⟨c, hc, hm⟩ := hkey ⟨e, heH⟩ hcov
        exact mem_filter.2 ⟨heH, heH, c, hc, hm⟩
      · intro e he e' he' h
        have heH := (Finset.mem_sdiff.1 (mem_filter.1 (mem_coe.1 he)).1).1
        have heH' := (Finset.mem_sdiff.1 (mem_filter.1 (mem_coe.1 he')).1).1
        simp only [heH, heH', ↓reduceDIte] at h
        exact congrArg Subtype.val (Sum.inl.inj (emb.injective h))
    have hSv : #(listAuxStar emb v) ≤ D := (card_listAuxStar_le emb v).trans (hdeg v)
    have hSvF : listAuxStar emb v ∈ (univ : Finset V).image (listAuxStar emb) :=
      mem_image_of_mem _ (mem_univ v)
    have hpos : 0 ≤ (D : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hγκ : 0 ≤ γ + 4 * κ := by linarith [hκ.1, hγ.1]
    have hbound : (#(listAuxStar emb v \ M.biUnion id) : ℝ) ≤
        (γ + 4 * κ) * D + (D : ℝ) ^ (1 / 20 : ℝ) := by
      by_cases hbig : (D : ℝ) ^ (1 / 20 : ℝ) ≤ #(listAuxStar emb v)
      · have h' := (abs_le.1 (hMcov _ hSvF hbig)).2
        have hS : (#(listAuxStar emb v) : ℝ) ≤ D := by exact_mod_cast hSv
        have h'' := mul_le_mul_of_nonneg_left hS hγκ
        nlinarith
      · rw [not_le] at hbig
        have h1 : (#(listAuxStar emb v \ M.biUnion id) : ℝ) ≤ #(listAuxStar emb v) := by
          exact_mod_cast card_le_card sdiff_subset
        have h2 : 0 ≤ (γ + 4 * κ) * D := mul_nonneg hγκ (Nat.cast_nonneg D)
        linarith
    exact le_trans (by exact_mod_cast hsub2) hbound

/-- **Kahn's list edge colouring theorem for $D \ge \sqrt n$.** Assume Corollary 4.3 of Kang,
Kelly, Kühn, Methuku and Osthus, in the form: for every integer $r \ge 2$, all
$\kappa, \gamma \in (0, 1)$ and every sufficiently large $n$, if $H$ is an $r$-uniform linear
hypergraph on $n$ vertices and $D$ is a real number with $D \ge n^{1/100}$ and
$|d_H(v) - D| \le \kappa D$ for every vertex $v$, then for every set $\mathcal F$ of at most
$n^{2 \log n}$ sets of vertices there is a matching $M \subseteq H$ (pairwise disjoint edges)
with $\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le 4 \kappa |S|$ for every $S \in \mathcal F$
with $|S| \ge D^{1/20}$, where $V(M)$ is the set of vertices covered by $M$. Then the following
holds (Theorem 4.6′). Let $\alpha \in (0, 1)$ and let $r \ge 2$ be an integer. For every
sufficiently large $n$: let $H$ be a linear hypergraph (any two distinct edges share at most one
vertex) on a set of $n$ vertices whose edges have at most $r$ vertices each, and let $D$ be an
integer with $\sqrt n \le D$ and $d_H(v) \le D$ for every vertex $v$, where $d_H(v)$ is the
number of edges containing $v$. Let $C$ be a finite set of colours with $|C| \ge (1 + \alpha) D$,
and give every edge $e$ a set $C(e) \subseteq C$ of forbidden colours with
$|C(e)| \le \alpha D / 2$. Then $H$ has a proper edge colouring $\varphi$ into $C$ (distinct
edges that share a vertex get distinct colours) with $\varphi(e) \notin C(e)$ for every edge $e$.

This is weaker than the paper's Theorem 4.6, which asks only that $D$ be sufficiently large in
terms of $\alpha$ and $r$; the case $D \ge \sqrt n$ is the only one the paper uses. The paper
takes Theorem 4.6 from J. Kahn, *Asymptotically good list-colorings*, J. Combin. Theory Ser. A
73 (1996); here it is derived from Corollary 4.3, with Lemma 4.4 used in an exact-degree form
proved in this project.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 4.6)][kang2023efl], the case $D \ge \sqrt n$. -/
theorem thm_4_6w (h43 : Cor43Statement) : Thm46wStatement := by
  intro α hα r hr
  obtain ⟨hα0, hα1⟩ := hα
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hκ₀ : α / 64 ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hα0 (by norm_num), by linarith⟩
  have hγ₀ : α / 8 ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hα0 (by norm_num), by linarith⟩
  have h160 : (0 : ℝ) < 160 * r := by linarith
  have hγ : α / (160 * r) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα0 h160, (div_lt_one h160).2 (by linarith)⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_exists_pseudorandomSubset h43 hκ₀ hγ₀)
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : ℕ, N₁ ≤ T ∧ 20 * (r + 2) ^ 3 ≤ T ∧
      (64 * r / α) ^ 20 ≤ (T : ℝ) :=
    ⟨max (max N₁ (20 * (r + 2) ^ 3)) ⌈(64 * r / α) ^ 20⌉₊,
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  filter_upwards [eventually_ge_atTop (T ^ 2), eventually_exists_partialListColoring h43 hr hγ hγ]
    with n hn hB V _ _ hV H D hlin hrH hD hdeg C _ _ hC forb hforb
  classical
  -- `D` is large
  have hTD : T ≤ D := by
    have h1 : (T : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (Nat.cast_nonneg T)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    exact_mod_cast h1.trans hD
  have hN₁D : N₁ ≤ D := hT1.trans hTD
  have hD20 : 20 * (r + 2) ^ 3 ≤ D := hT2.trans hTD
  have hDK : (64 * r / α) ^ 20 ≤ (D : ℝ) := hT3.trans (by exact_mod_cast hTD)
  have hpow3 : 1 ≤ (r + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hD8 : 8 ≤ D := le_trans (by linarith) hD20
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD8' : (8 : ℝ) ≤ D := by exact_mod_cast hD8
  have hnD : n ≤ D ^ 2 := by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : Real.sqrt n ≤ D := by rw [Real.sqrt_eq_rpow]; exact hD
    have h2 := Real.sq_sqrt h0
    have h3 := Real.sqrt_nonneg (n : ℝ)
    have h4 : (n : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h4
  -- shrink the colour set to `⌈(1 + α) D⌉ ≤ 3D` colours
  obtain ⟨m, hm1, hmC, hm3⟩ : ∃ m : ℕ, (1 + α) * D ≤ (m : ℝ) ∧ m ≤ Fintype.card C ∧
      m ≤ 3 * D := by
    refine ⟨⌈(1 + α) * (D : ℝ)⌉₊, Nat.le_ceil _, Nat.ceil_le.2 hC, ?_⟩
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + α) hD0.le)
    have h2 : (⌈(1 + α) * (D : ℝ)⌉₊ : ℝ) < 3 * D + 1 := by nlinarith
    have h3 : ⌈(1 + α) * (D : ℝ)⌉₊ < 3 * D + 1 := by exact_mod_cast h2
    omega
  have hDm : D ≤ m := by
    have : (D : ℝ) ≤ m := le_trans (by nlinarith) hm1
    exact_mod_cast this
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card C by rw [Fintype.card_fin]; exact hmC)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨fb, hfb, hfbmem⟩ : ∃ fb : Finset V → Finset (Fin m),
      (∀ e ∈ H, (#(fb e) : ℝ) ≤ α * D / 2) ∧ ∀ e x, x ∈ fb e ↔ ι x ∈ forb e := by
    refine ⟨fun e => univ.filter fun x => ι x ∈ forb e, fun e he => ?_, fun e x => ?_⟩
    · have : #(univ.filter fun x => ι x ∈ forb e) ≤ #(forb e) :=
        card_le_card_of_injOn ι (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2) ι.injective.injOn
      exact le_trans (by exact_mod_cast this) (hforb e he)
    · simp only [mem_filter, mem_univ, true_and]
  -- every edge keeps at least `(1 + α/2) D` allowed colours
  have hSe : ∀ e ∈ H, (1 + α / 2) * D ≤ (#(univ \ fb e) : ℝ) := by
    intro e he
    have h1 := card_sdiff_add_card_eq_card (subset_univ (fb e))
    rw [card_univ, Fintype.card_fin] at h1
    have h2 : (#(univ \ fb e) : ℝ) + #(fb e) = m := by exact_mod_cast h1
    linarith [hfb e he]
  -- the colour split
  have h𝒮 : (#(H.image fun e => univ \ fb e) : ℝ) ≤ (m : ℝ) ^ 4 := by
    have hHc : #H ≤ 1 + n * D := by
      have := card_le_one_add_card_mul H D hdeg
      rwa [hV] at this
    have h2 : 1 + n * D ≤ m ^ 4 := by
      have h3 : n * D ≤ D ^ 2 * D := Nat.mul_le_mul hnD le_rfl
      have h4 : D ^ 2 * D ≤ m ^ 3 := by
        calc D ^ 2 * D = D ^ 3 := by ring
          _ ≤ m ^ 3 := Nat.pow_le_pow_left hDm 3
      have h5 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ (by omega)
      have h6 : 2 * m ^ 3 ≤ m ^ 4 := by
        calc 2 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul (by omega) le_rfl
          _ = m ^ 4 := by ring
      linarith
    exact_mod_cast card_image_le.trans (hHc.trans h2)
  obtain ⟨C₁, hC₁⟩ := hN₁ m (hN₁D.trans hDm) (Fin m) (Fintype.card_fin m) _ h𝒮
  have hm20 : ((m : ℝ) - 1) ^ (1 / 20 : ℝ) ≤ D := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h1 : (m : ℝ) - 1 ≤ (D : ℝ) ^ 20 := by
      have h2 : (m : ℝ) ≤ 3 * D := by exact_mod_cast hm3
      have h3 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    simpa using rpow_one_div_le_of_le_pow (k := 20) (by norm_num) (by linarith) hD0.le h1
  have hsplit : ∀ e ∈ H, (D : ℝ) ≤ #((univ \ fb e) ∩ C₁) ∧
      α / 16 * D ≤ #((univ \ fb e) \ C₁) := by
    intro e he
    have hS := hSe e he
    have hDS : (D : ℝ) ≤ #(univ \ fb e) := by nlinarith
    obtain ⟨hlo, hhi⟩ := abs_le.1 (hC₁ (univ \ fb e) (mem_image.2 ⟨e, he, rfl⟩) (hm20.trans hDS))
    have hsum : (#((univ \ fb e) \ C₁) : ℝ) + #((univ \ fb e) ∩ C₁) = #(univ \ fb e) := by
      exact_mod_cast card_sdiff_add_card_inter _ _
    have hk : (1 - 3 * α / 16) * ((1 + α / 2) * D) ≤ (1 - 3 * α / 16) * #(univ \ fb e) :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    have hk2 : 0 ≤ α * D * (10 - 3 * α) :=
      mul_nonneg (mul_nonneg hα0.le hD0.le) (by linarith)
    have hk3 : α / 16 * D ≤ α / 16 * #(univ \ fb e) :=
      mul_le_mul_of_nonneg_left hDS (by linarith)
    constructor
    · nlinarith
    · nlinarith
  -- lists of `D` colours in `C₁`
  have hLex : ∀ e, ∃ t ⊆ (univ \ fb e) ∩ C₁, e ∈ H → #t = D := by
    intro e
    by_cases he : e ∈ H
    · obtain ⟨t, ht, htc⟩ := exists_subset_card_eq
        (show D ≤ #((univ \ fb e) ∩ C₁) by exact_mod_cast (hsplit e he).1)
      exact ⟨t, ht, fun _ => htc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h he⟩
  choose L hLsub hLcard using hLex
  obtain ⟨Hc, hHcH, φ₁, hφ₁, hφ₁L, hrem⟩ := hB V hV H D hlin hrH hD20 hnD hdeg (Fin m)
    (by rw [Fintype.card_fin]; exact hm3) L hLcard
  -- the leftover edges are coloured greedily from `C₂ = Fin m \ C₁`
  have hroom : ∀ e ∈ H \ Hc, #((H \ Hc).filter fun f => f ≠ e ∧ (e ∩ f).Nonempty) <
      #((univ \ fb e) \ C₁) := by
    intro e he
    have heH := (Finset.mem_sdiff.1 he).1
    have hsub : ((H \ Hc).filter fun f => f ≠ e ∧ (e ∩ f).Nonempty) ⊆
        e.biUnion fun v => (H \ Hc).filter fun f => v ∈ f := by
      intro f hf
      obtain ⟨hf1, -, v, hv⟩ := mem_filter.1 hf
      rw [mem_inter] at hv
      exact mem_biUnion.2 ⟨v, hv.1, mem_filter.2 ⟨hf1, hv.2⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have ht0 : 0 ≤ (D : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hB0 : 0 ≤ (α / (160 * r) + 4 * (α / (160 * r))) * D + (D : ℝ) ^ (1 / 20 : ℝ) :=
      add_nonneg (mul_nonneg (by linarith [hγ.1]) hD0.le) ht0
    have h2 : (∑ v ∈ e, (#((H \ Hc).filter fun f => v ∈ f) : ℝ)) ≤
        ∑ _v ∈ e, ((α / (160 * r) + 4 * (α / (160 * r))) * D + (D : ℝ) ^ (1 / 20 : ℝ)) :=
      sum_le_sum fun v _ => hrem v
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (#e : ℝ) ≤ r := by exact_mod_cast hrH e heH
    have h4 : (#((H \ Hc).filter fun f => f ≠ e ∧ (e ∩ f).Nonempty) : ℝ) ≤
        r * ((α / (160 * r) + 4 * (α / (160 * r))) * D + (D : ℝ) ^ (1 / 20 : ℝ)) :=
      ((by exact_mod_cast h1 : (#((H \ Hc).filter fun f => f ≠ e ∧ (e ∩ f).Nonempty) : ℝ) ≤
        ∑ v ∈ e, (#((H \ Hc).filter fun f => v ∈ f) : ℝ))).trans
        (h2.trans (mul_le_mul_of_nonneg_right h3 hB0))
    have hrγ : (r : ℝ) * (α / (160 * r)) = α / 160 := by
      rw [mul_comm (r : ℝ), div_mul_eq_mul_div, mul_div_mul_right _ _ hr0.ne']
    have h5 : (r : ℝ) * ((α / (160 * r) + 4 * (α / (160 * r))) * D + (D : ℝ) ^ (1 / 20 : ℝ)) =
        5 * ((r : ℝ) * (α / (160 * r))) * D + (D : ℝ) ^ (1 / 20 : ℝ) * r := by ring
    rw [h5, hrγ] at h4
    have hK1 : 1 ≤ 64 * r / α := (one_le_div hα0).2 (by linarith)
    have hKt : (D : ℝ) ^ (1 / 20 : ℝ) * (64 * r / α) ≤ D := rpow_one_div_twenty_mul_le hK1 hDK
    have ht64 : (D : ℝ) ^ (1 / 20 : ℝ) * (64 * r) ≤ D * α := by
      calc (D : ℝ) ^ (1 / 20 : ℝ) * (64 * r) = (D : ℝ) ^ (1 / 20 : ℝ) * (64 * r / α) * α := by
            rw [mul_assoc, div_mul_cancel₀ _ hα0.ne']
        _ ≤ D * α := mul_le_mul_of_nonneg_right hKt hα0.le
    have h6 := (hsplit e heH).2
    have h7 := mul_pos hα0 hD0
    have h8 : (#((H \ Hc).filter fun f => f ≠ e ∧ (e ∩ f).Nonempty) : ℝ) <
        #((univ \ fb e) \ C₁) := by nlinarith
    exact_mod_cast h8
  obtain ⟨φ₂, hφ₂, hφ₂L⟩ := exists_listEdgeColoring (H \ Hc) (fun e => (univ \ fb e) \ C₁) hroom
  refine ⟨fun e => if e ∈ Hc then ι (φ₁ e) else ι (φ₂ e), ?_, ?_⟩
  · intro e he f hf hef hint hφ
    by_cases heC : e ∈ Hc <;> by_cases hfC : f ∈ Hc <;>
      simp only [heC, hfC, ↓reduceIte] at hφ
    · exact hφ₁ e heC f hfC hef hint (ι.injective hφ)
    · have h1 : φ₁ e ∈ C₁ := (mem_inter.1 (hLsub e (hφ₁L e heC))).2
      have h2 : φ₂ f ∉ C₁ := (Finset.mem_sdiff.1 (hφ₂L f (Finset.mem_sdiff.2 ⟨hf, hfC⟩))).2
      exact h2 (ι.injective hφ ▸ h1)
    · have h1 : φ₁ f ∈ C₁ := (mem_inter.1 (hLsub f (hφ₁L f hfC))).2
      have h2 : φ₂ e ∉ C₁ := (Finset.mem_sdiff.1 (hφ₂L e (Finset.mem_sdiff.2 ⟨he, heC⟩))).2
      exact h2 ((ι.injective hφ).symm ▸ h1)
    · exact hφ₂ e (Finset.mem_sdiff.2 ⟨he, heC⟩) f (Finset.mem_sdiff.2 ⟨hf, hfC⟩) hef hint
        (ι.injective hφ)
  · intro e he
    by_cases heC : e ∈ Hc
    · simp only [heC, ↓reduceIte]
      rw [← hfbmem]
      exact (Finset.mem_sdiff.1 (mem_inter.1 (hLsub e (hφ₁L e heC))).1).2
    · simp only [heC, ↓reduceIte]
      rw [← hfbmem]
      exact (Finset.mem_sdiff.1
        (Finset.mem_sdiff.1 (hφ₂L e (Finset.mem_sdiff.2 ⟨he, heC⟩))).1).2

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
