/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-!
# Relative chains of the closed star complement and chains of the link

Let `S` be a finite simplicial complex on the vertex set `ℕ` (a family of finite sets closed
under taking subsets) and `F` a finite set. The faces of `S` not containing `F` form a
subcomplex, so the relative simplicial chain complex of the pair
`(S, {G ∈ S | ¬ F ⊆ G})` is spanned by the faces of `S` that contain `F`. Sending `G ↦ G \ F`
identifies these faces with the faces of `link S F`, lowering the number of vertices by `#F`,
and, up to the sign `linkSign F G` of each face, carries the relative boundary matrices onto the
augmented boundary matrices of the link (`boundaryMatrix_star_apply`). Hence the relative
rational Betti numbers of the pair in index `i + #F` are the reduced Betti numbers of the link in
index `i` (`relativeBetti_closedStarComplement`).

The relative Betti numbers of a pair `(K, K₀)` are the reduced Betti numbers of the family
`K \ K₀` (`relativeBetti`): its boundary matrices are those of the quotient chain complex of `K`
by `K₀`, since a face of `K \ K₀` has its faces in `K`.
-/

@[expose] public section

open Finset MathlibExt.Combinatorics.RationalSimplicialHomologyShared

namespace MathlibExt.AlgebraicTopology.SimplicialComplex

/-- **Relative reduced Betti numbers.** For finite families $K$ and $K_0$ of finite subsets of
$\mathbb{N}$ and $k \in \mathbb{N}$, the relative Betti number of $(K, K_0)$ indexed by $k$ is the
reduced Betti number of the family $K \setminus K_0$ indexed by $k$: the number of members of
$K \setminus K_0$ with $k$ elements, minus the ranks over $\mathbb{Q}$ of the boundary matrices of
$K \setminus K_0$ from $k$-element to $(k-1)$-element members (omitted for $k = 0$) and from
$(k+1)$-element to $k$-element members.

When $K$ is a simplicial complex and $K_0 \subseteq K$ is a subcomplex containing $\emptyset$,
this is $\dim_{\mathbb{Q}} H_{k-1}(K, K_0; \mathbb{Q})$, the rational relative simplicial
homology in degree $k - 1$. -/
noncomputable def relativeBetti (K K₀ : Finset (Finset ℕ)) (k : ℕ) : ℤ :=
  reducedBetti (K \ K₀) k

/-- **Sign of a face relative to a set.** For finite sets $F, G \subseteq \mathbb{N}$, the sign
of $G$ relative to $F$ is $(-1)^m$, where $m$ is the number of pairs $(w, h)$ with $w \in F$,
$h \in G \setminus F$ and $w < h$. -/
def linkSign (F G : Finset ℕ) : ℚ := (-1) ^ ∑ h ∈ G \ F, (F.filter (· < h)).card

/-- The sign of a face relative to a set is nonzero. -/
theorem linkSign_ne_zero (F G : Finset ℕ) : linkSign F G ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- The sign of a face relative to a set squares to $1$. -/
theorem linkSign_mul_self (F G : Finset ℕ) : linkSign F G * linkSign F G = 1 := by
  unfold linkSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- For $F \subseteq \sigma$ and $v \in \mathbb{N}$, the number of elements of $\sigma$ below $v$
is the number of elements of $\sigma \setminus F$ below $v$ plus the number of elements of $F$
below $v$. -/
theorem card_filter_lt_eq_sdiff_add {F σ : Finset ℕ} (hF : F ⊆ σ) (v : ℕ) :
    (σ.filter (· < v)).card = ((σ \ F).filter (· < v)).card + (F.filter (· < v)).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_left)]
  congr 1
  ext x
  simp only [mem_filter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨hx, hxv⟩
    by_cases hxF : x ∈ F <;> simp_all
  · rintro (⟨⟨hx, -⟩, hxv⟩ | ⟨hx, hxv⟩)
    · exact ⟨hx, hxv⟩
    · exact ⟨hF hx, hxv⟩

/-- For $v \notin \tau \cup F$, the sign of $\tau \cup \{v\}$ relative to $F$ is the sign of
$\tau$ relative to $F$ times $(-1)^{\#\{w \in F \mid w < v\}}$. -/
theorem linkSign_insert {F τ : Finset ℕ} {v : ℕ} (hv : v ∉ τ ∪ F) :
    linkSign F (insert v τ) = linkSign F τ * (-1) ^ (F.filter (· < v)).card := by
  unfold linkSign
  rw [insert_sdiff_of_notMem _ (fun h => hv (mem_union_right _ h)), sum_insert, pow_add,
    mul_comm]
  simp only [mem_sdiff]
  exact fun h => hv (mem_union_left _ h.1)

/-- For finite sets $F \subseteq \sigma$, $F \subseteq \tau$ and $v \notin F$, removing $v$ from
$\sigma$ gives $\tau$ exactly when removing $v$ from $\sigma \setminus F$ gives
$\tau \setminus F$. -/
theorem erase_eq_iff_sdiff_erase_eq {F σ τ : Finset ℕ} (hσ : F ⊆ σ) (hτ : F ⊆ τ) {v : ℕ}
    (hv : v ∉ F) : σ.erase v = τ ↔ (σ \ F).erase v = τ \ F := by
  constructor
  · rintro rfl
    ext x
    simp only [mem_erase, mem_sdiff]
    tauto
  · intro h
    ext x
    by_cases hx : x ∈ F
    · simp only [mem_erase]
      exact ⟨fun _ => hτ hx, fun _ => ⟨fun e => hv (e ▸ hx), hσ hx⟩⟩
    · have := congrArg (x ∈ ·) h
      simp only [mem_erase, mem_sdiff, eq_iff_iff] at this
      simp only [mem_erase]
      tauto

/-- **Boundary coefficients through a link.** For finite sets $F \subseteq \sigma$ and
$F \subseteq \tau$ of natural numbers, the boundary coefficient
$\sum_{v \in \sigma} [\sigma \setminus \{v\} = \tau]\,(-1)^{\#\{w \in \sigma \mid w < v\}}$
equals $\varepsilon_F(\tau)\,\varepsilon_F(\sigma)$ times the boundary coefficient of
$(\tau \setminus F, \sigma \setminus F)$, where $\varepsilon_F$ is `linkSign F`. -/
theorem boundary_coeff_eq_linkSign_mul {F σ τ : Finset ℕ} (hσ : F ⊆ σ) (hτ : F ⊆ τ) :
    (∑ v ∈ σ, if σ.erase v = τ then ((-1 : ℚ) ^ (σ.filter (· < v)).card) else 0) =
      linkSign F τ * linkSign F σ *
        ∑ v ∈ σ \ F, if (σ \ F).erase v = τ \ F then
          ((-1 : ℚ) ^ ((σ \ F).filter (· < v)).card) else 0 := by
  rw [mul_sum, ← sum_sdiff hσ, sum_eq_zero (s := F), add_zero]
  · refine sum_congr rfl fun v hv => ?_
    have hvF : v ∉ F := (mem_sdiff.1 hv).2
    simp only [← erase_eq_iff_sdiff_erase_eq hσ hτ hvF]
    split_ifs with h
    · subst h
      have hσeq : σ = insert v (σ.erase v) := (insert_erase (mem_sdiff.1 hv).1).symm
      have hvn : v ∉ σ.erase v ∪ F := by simp [hvF]
      have hs : linkSign F σ =
          linkSign F (σ.erase v) * (-1) ^ (F.filter (· < v)).card := by
        conv_lhs => rw [hσeq]
        exact linkSign_insert hvn
      rw [hs, card_filter_lt_eq_sdiff_add hσ, pow_add]
      calc (-1 : ℚ) ^ ((σ \ F).filter (· < v)).card * (-1) ^ (F.filter (· < v)).card
          = (linkSign F (σ.erase v) * linkSign F (σ.erase v)) *
            ((-1) ^ (F.filter (· < v)).card * (-1) ^ ((σ \ F).filter (· < v)).card) := by
            rw [linkSign_mul_self]; ring
        _ = _ := by ring
    · simp
  · intro v hv
    rw [ite_eq_right_iff]
    rintro rfl
    simpa using hτ hv

/-- **Faces of the star and of the link.** For a simplicial complex $S$ on $\mathbb{N}$, a finite
set $F \subseteq \mathbb{N}$ and $n = k + \#F$, the map $G \mapsto G \setminus F$ is a bijection
from the $n$-element members of $S$ containing $F$ to the $k$-element faces of
$\operatorname{link}_S(F)$, with inverse $H \mapsto H \cup F$. -/
def starLinkEquiv {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S) (F : Finset ℕ) {n k : ℕ}
    (h : n = k + F.card) :
    facesOfCard (S.filter (F ⊆ ·)) n ≃ facesOfCard (link S F) k where
  toFun G := ⟨G.1 \ F, by
    obtain ⟨G, hG⟩ := G
    simp only [facesOfCard, link, mem_filter] at hG ⊢
    refine ⟨⟨hS G hG.1.1 _ sdiff_subset, disjoint_sdiff_self_left, ?_⟩, ?_⟩
    · rw [sdiff_union_of_subset hG.1.2]
      exact hG.1.1
    · rw [card_sdiff_of_subset hG.1.2]
      omega⟩
  invFun H := ⟨H.1 ∪ F, by
    obtain ⟨H, hH⟩ := H
    simp only [facesOfCard, link, mem_filter] at hH ⊢
    refine ⟨⟨hH.1.2.2, subset_union_right⟩, ?_⟩
    rw [card_union_of_disjoint hH.1.2.1]
    omega⟩
  left_inv G := Subtype.ext (sdiff_union_of_subset (mem_filter.1 (mem_filter.1 G.2).1).2)
  right_inv H := Subtype.ext (union_sdiff_cancel_right (mem_filter.1 (mem_filter.1 H.2).1).2.1)

/-- The bijection `starLinkEquiv` sends a face $G$ containing $F$ to $G \setminus F$. -/
@[simp]
theorem starLinkEquiv_apply_coe {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S)
    (F : Finset ℕ) {n k : ℕ} (h : n = k + F.card) (G : facesOfCard (S.filter (F ⊆ ·)) n) :
    (starLinkEquiv hS F h G : Finset ℕ) = G.1 \ F :=
  rfl

/-- **Rank under signed reindexing.** If the entries of a rational matrix $A$ are
$A_{ij} = a_i\, b_j\, B_{e_1(i)\, e_2(j)}$ for bijections $e_1, e_2$ of the index types and nonzero
scalars $a_i, b_j$, then $A$ and $B$ have the same rank. -/
theorem rank_eq_of_apply_eq_mul {m n m' n' : Type*} [Finite m] [Fintype n] [Fintype n']
    (A : Matrix m n ℚ) (B : Matrix m' n' ℚ) (e₁ : m ≃ m') (e₂ : n ≃ n') (a : m → ℚ) (b : n → ℚ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) (h : ∀ i j, A i j = a i * b j * B (e₁ i) (e₂ j)) :
    A.rank = B.rank := by
  classical
  have := Fintype.ofFinite m
  have hA : A = Matrix.diagonal a * B.submatrix e₁ e₂ * Matrix.diagonal b := by
    ext i j
    simp [h]
    ring
  rw [hA, Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det,
    Matrix.rank_submatrix]
  · simp [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, ha]
  · simp [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, hb]

/-- **Relative boundary matrices of the star are signed link boundary matrices.** For a
simplicial complex $S$ on $\mathbb{N}$, a finite set $F$ and $n = k + \#F$, the boundary matrix
$\partial_n$ of the family $\{G \in S \mid F \subseteq G\}$ has entry
$\varepsilon_F(\tau)\,\varepsilon_F(\sigma)\,(\partial^{\operatorname{link}}_k)_{\tau \setminus F,\,
\sigma \setminus F}$ at $(\tau, \sigma)$, where $\partial^{\operatorname{link}}_k$ is the boundary
matrix of $\operatorname{link}_S(F)$ and $\varepsilon_F$ is `linkSign F`. In other words
$G \mapsto \varepsilon_F(G)\,(G \setminus F)$ is an isomorphism, lowering degrees by $\#F$, from
the relative chain complex of $(S, \{G \in S \mid F \not\subseteq G\})$ to the augmented chain
complex of the link. -/
theorem boundaryMatrix_star_apply {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S)
    (F : Finset ℕ) {n k : ℕ} (h : n = k + F.card) (τ σ) :
    boundaryMatrix (S.filter (F ⊆ ·)) n τ σ =
      linkSign F τ.1 * linkSign F σ.1 *
        boundaryMatrix (link S F) k (starLinkEquiv hS F h τ)
          (starLinkEquiv hS F (n := n + 1) (k := k + 1) (by omega) σ) := by
  have hτ := (mem_filter.1 (mem_filter.1 τ.2).1).2
  have hσ := (mem_filter.1 (mem_filter.1 σ.2).1).2
  simp only [boundaryMatrix, starLinkEquiv, Equiv.coe_fn_mk]
  exact boundary_coeff_eq_linkSign_mul hσ hτ

/-- For a simplicial complex $S$ on $\mathbb{N}$, a finite set $F$ and $n = k + \#F$, the boundary
matrix $\partial_n$ of $\{G \in S \mid F \subseteq G\}$ and the boundary matrix $\partial_k$ of
$\operatorname{link}_S(F)$ have the same rank over $\mathbb{Q}$. -/
theorem rank_boundaryMatrix_star {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S)
    (F : Finset ℕ) {n k : ℕ} (h : n = k + F.card) :
    (boundaryMatrix (S.filter (F ⊆ ·)) n).rank = (boundaryMatrix (link S F) k).rank :=
  rank_eq_of_apply_eq_mul _ _ _ _ _ _ (fun _ => linkSign_ne_zero _ _)
    (fun _ => linkSign_ne_zero _ _) (boundaryMatrix_star_apply hS F h)

/-- For a simplicial complex $S$ on $\mathbb{N}$, a finite set $F$ and $n = k + \#F$, the members
of $S$ with $n$ elements containing $F$ are as many as the $k$-element faces of
$\operatorname{link}_S(F)$. -/
theorem card_facesOfCard_star {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S)
    (F : Finset ℕ) {n k : ℕ} (h : n = k + F.card) :
    (facesOfCard (S.filter (F ⊆ ·)) n).card = (facesOfCard (link S F) k).card := by
  simpa using Fintype.card_congr (starLinkEquiv hS F h)

/-- A finite family of finite subsets of $\mathbb{N}$ has no member with $n < \#F$ elements
containing $F$. -/
theorem facesOfCard_star_eq_empty (S : Finset (Finset ℕ)) (F : Finset ℕ) {n : ℕ}
    (h : n < F.card) : facesOfCard (S.filter (F ⊆ ·)) n = ∅ := by
  ext G
  simp only [facesOfCard, mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hG hGn
  have := card_le_card hG.2
  omega

/-- For $n < \#F$, the boundary matrix $\partial_n$ of the members of $S$ containing $F$ has rank
$0$: it has no rows. -/
theorem rank_boundaryMatrix_star_of_lt (S : Finset (Finset ℕ)) (F : Finset ℕ) {n : ℕ}
    (h : n < F.card) : (boundaryMatrix (S.filter (F ⊆ ·)) n).rank = 0 := by
  have : IsEmpty (facesOfCard (S.filter (F ⊆ ·)) n) := by
    rw [facesOfCard_star_eq_empty S F h]
    infer_instance
  exact le_antisymm ((Matrix.rank_le_card_height _).trans (by simp)) (Nat.zero_le _)

/-- **Betti numbers of the star are those of the link.** For a simplicial complex $S$ on
$\mathbb{N}$, a finite set $F$ and $i \in \mathbb{N}$, the reduced Betti number of the family
$\{G \in S \mid F \subseteq G\}$ indexed by $i + \#F$ equals the reduced Betti number of
$\operatorname{link}_S(F)$ indexed by $i$. -/
theorem reducedBetti_star {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S)
    (F : Finset ℕ) (i : ℕ) :
    reducedBetti (S.filter (F ⊆ ·)) (i + F.card) = reducedBetti (link S F) i := by
  unfold reducedBetti
  rw [card_facesOfCard_star hS F rfl, rank_boundaryMatrix_star hS F rfl]
  congr 2
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_left rfl]
    split_ifs with h0
    · rfl
    · rw [rank_boundaryMatrix_star_of_lt S F (by omega)]
      rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      rank_boundaryMatrix_star hS F (k := i - 1) (by omega)]

/-- The members of $S$ not in $\{G \in S \mid F \not\subseteq G\}$ are the members of $S$
containing $F$. -/
theorem sdiff_filter_not_subset (S : Finset (Finset ℕ)) (F : Finset ℕ) :
    S \ S.filter (fun G => ¬ F ⊆ G) = S.filter (F ⊆ ·) := by
  ext G
  simp only [mem_sdiff, mem_filter]
  tauto

/-- **Relative Betti numbers of the closed star complement.** Let $S$ be a simplicial complex on
$\mathbb{N}$, $F \subseteq \mathbb{N}$ a finite set and $S_0 = \{G \in S \mid F \not\subseteq G\}$
the subcomplex of faces not containing $F$. For every $i \in \mathbb{N}$, the relative Betti
number of $(S, S_0)$ indexed by $i + \#F$ equals the reduced Betti number of
$\operatorname{link}_S(F)$ indexed by $i$; that is,
$H_{i + \#F - 1}(S, S_0; \mathbb{Q}) \cong \tilde H_{i - 1}(\operatorname{link}_S(F); \mathbb{Q})$
in dimension. -/
theorem relativeBetti_closedStarComplement {S : Finset (Finset ℕ)} (hS : IsSimplicialComplex S)
    (F : Finset ℕ) (i : ℕ) :
    relativeBetti S (S.filter fun G => ¬ F ⊆ G) (i + F.card) = reducedBetti (link S F) i := by
  rw [relativeBetti, sdiff_filter_not_subset, reducedBetti_star hS]

end MathlibExt.AlgebraicTopology.SimplicialComplex
