/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import MathlibExt.LinearAlgebra.Matrix.HermitianInertia
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smith's theorem on a single positive adjacency eigenvalue

The spectral counts below are counts of indices, with multiplicity. Removing isolated vertices
before testing for a complete multipartite graph is essential. Complete multipartite structure
factors the adjacency form through the part sums. Failure of this structure in the support
already gives a four-label principal submatrix with two positive eigenvalues.
-/
namespace SimpleGraph.SmithInertia
open Matrix Finset Function
open scoped Matrix ComplexConjugate
variable {V W I : Type*}

/-- **Adjacency inertia.** The positive, negative and zero counts of the real eigenvalues
of the ordinary zero-one adjacency matrix, with algebraic multiplicity. We use its complex
Hermitian realization; the three coordinates count eigenvalue indices, not distinct values.

Source: Duan, Huang, Huang, Stanić and Wang, [*A complete characterization of graphs with exactly two positive eigenvalues*, arXiv:1805.09151v3 (2022), §1, p. 1](https://arxiv.org/pdf/1805.09151v3#page=1), inertia of a graph. -/
public noncomputable def inertia [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] : ℕ × ℕ × ℕ :=
  let d := (G.isHermitian_adjMatrix ℂ).eigenvalues
  ({i | 0 < d i}.ncard, {i | d i < 0}.ncard, {i | d i = 0}.ncard)

private noncomputable abbrev pos {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (h :
    A.IsHermitian) := {i | 0 < h.eigenvalues i}.ncard

private lemma pos_pull [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {A :
    Matrix W W ℂ} {B : Matrix V V ℂ} (a : A.IsHermitian) (b : B.IsHermitian) (P : Matrix W V ℂ)
      (eq : B = Pᴴ * A * P) : pos b ≤ pos a := by
  obtain ⟨S, dim, good⟩ := b.isGreatest_positiveSubspaceDims.1.1
  let F := P.mulVecLin.comp S.subtype
  have form (x : V → ℂ) : star x ⬝ᵥ B *ᵥ x = star (P *ᵥ x) ⬝ᵥ A *ᵥ (P *ᵥ x) := by
    rw [eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have inj : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr; intro x hx; by_contra ne
    have h := good x x.property (by simpa using ne); rw [form] at h
    change P *ᵥ x.val = 0 at hx; simp [hx] at h
  apply a.isGreatest_positiveSubspaceDims.1.2
  refine ⟨LinearMap.range F, (LinearMap.finrank_range_of_inj inj).trans dim, ?_⟩
  rintro _ ⟨x, rfl⟩ ne
  change 0 < (star (P *ᵥ x.val) ⬝ᵥ A *ᵥ (P *ᵥ x.val)).re
  rw [← form]; apply good _ x.property; intro eq; apply ne; change P *ᵥ x.val = 0; simp [eq]

private lemma pos_sub [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {A :
    Matrix W W ℂ} {B : Matrix V V ℂ} (a : A.IsHermitian) (b : B.IsHermitian) (f : V → W) (eq : B =
      A.submatrix f f) : pos b ≤ pos a := by
  let P := (1 : Matrix W W ℂ).submatrix (Equiv.refl W) f
  apply pos_pull a b P
  rw [eq]
  unfold P
  rw [conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul f (Equiv.refl W),
    mul_submatrix_one (Equiv.refl W) f]
  rfl

/-- **Induced subgraphs cannot increase the positive adjacency index.** Restriction to a
principal submatrix is compression along the coordinate inclusion. A positive subspace of
the compression embeds as a positive subspace of the full form.

Source: Duan et al., [Lemma 2.1, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3), monotonicity of the positive index. -/
public theorem positive_mono [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G :
    SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ↪g H) :
      (inertia G).1 ≤ (inertia H).1 := pos_sub _ _ e (e.submatrix_adjMatrix ℂ).symm

private lemma counts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (inertia G).1 + (inertia G).2.1 = (G.adjMatrix ℂ).rank ∧ (inertia G).2.2 =
      Fintype.card V - (G.adjMatrix ℂ).rank := by
  classical
  let h := G.isHermitian_adjMatrix ℂ
  let d := h.eigenvalues
  let p : Set V := {i | 0 < d i}; let q : Set V := {i | d i < 0}; let nz : Set V := {i | d i ≠ 0}
  have eq : p ∪ q = nz := by
    ext i
    change 0 < d i ∨ d i < 0 ↔ d i ≠ 0
    exact ⟨fun h => h.elim (·.ne') (·.ne), fun h => (lt_or_gt_of_ne h).symm⟩
  have rank : nz.ncard = (G.adjMatrix ℂ).rank := by
    rw [h.rank_eq_card_non_zero_eigs]; exact (Set.fintypeCard_eq_ncard nz).symm
  have dis : Disjoint p q := Set.disjoint_left.mpr (fun {i} (a : 0 < d i)
    (b : d i < 0) => a.not_gt b)
  change p.ncard + q.ncard = _ ∧ _; refine ⟨by rw [← Set.ncard_union_eq dis, eq, rank], ?_⟩
  have z : {i | d i = 0}=nzᶜ := by ext i; simp [nz]
  change {i | d i = 0}.ncard = _; rw [z, Set.ncard_compl, rank, Nat.card_eq_fintype_card]

private lemma pos_of_edge [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} (ed : G.Adj v w) : 0 < (inertia G).1 := by
  classical
  let h := G.isHermitian_adjMatrix ℂ
  let d := h.eigenvalues
  change 0 < ({i | 0 < d i} : Set V).ncard; rw [Set.ncard_pos]; by_contra none
  have non (i : V) : d i ≤ 0 := le_of_not_gt (fun gt => none ⟨i, gt⟩)
  have tr : ∑ i, d i = 0 := by
    have t := h.trace_eq_sum_eigenvalues
    have empty : (G.adjMatrix ℂ).trace = 0 := by simp [Matrix.trace, Matrix.diag, adjMatrix_apply]
    rw [empty] at t
    change (0:ℂ) = ∑ i, ((d i:ℝ):ℂ) at t
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re, d] using
      congrArg Complex.re t.symm
  have zero (i : V) : d i = 0 := (sum_eq_zero_iff_of_nonpos (fun i _ => non i)).mp tr i (mem_univ _)
  have vanish := h.spectral_theorem; have dz : diagonal (fun i => ((d i:ℝ):ℂ)) = 0 := by
    ext i j; simp [zero, diagonal]
  rw [show diagonal (RCLike.ofReal ∘ h.eigenvalues) = 0 from dz] at vanish
  simp only [map_zero] at vanish
  have vwij := congrFun (congrFun vanish v) w; simp [adjMatrix_apply, ed] at vwij

private abbrev clique (I : Type*) [DecidableEq I] := (⊤ : SimpleGraph I).adjMatrix ℂ

private lemma clique_matrix [DecidableEq I] : clique I = of (fun _ _ : I =>
    (1:ℂ)) - 1 := by
  ext i j; by_cases e : i = j <;> simp [clique, adjMatrix_apply, top_adj, e]

private lemma clique_mv [Fintype I] [DecidableEq I] (x : I → ℂ) (i : I) : (clique I *ᵥ x) i =
    (∑ j, x j) - x i := by
  rw [clique_matrix, sub_mulVec, one_mulVec]; simp [mulVec, dotProduct]

private lemma clique_pos_le (I : Type*) [Fintype I] [DecidableEq I] : (inertia (⊤ :
    SimpleGraph I)).1 ≤ 1 := by
  classical
  let h := (⊤ : SimpleGraph I).isHermitian_adjMatrix ℂ
  obtain ⟨S, dim, good⟩ := h.isGreatest_positiveSubspaceDims.1.1
  -- The all-ones form vanishes on zero-sum vectors, leaving minus the squared norm.
  let F : S →ₗ[ℂ] ℂ := (∑ i : I, LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).comp S.subtype
  have inj : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx; by_contra ne; have gt := good x.val x.property (by simpa using ne)
    have s : (∑ j, x.val j) = 0 := by simpa [F] using hx
    change 0 < (star x.val ⬝ᵥ clique I *ᵥ x.val).re at gt
    apply gt.not_ge
    rw [dotProduct, Complex.re_sum]
    apply sum_nonpos
    intro i _
    rw [clique_mv, s, zero_sub, mul_neg, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self]
    simpa using Complex.normSq_nonneg (x.val i)
  change {i | 0 < h.eigenvalues i}.ncard ≤ 1
  rw [← dim]; simpa using LinearMap.finrank_le_finrank_of_injective inj

private lemma clique_rank [Fintype I] [DecidableEq I] (two : 2 ≤ Fintype.card I) :
    (clique I).rank = Fintype.card I := by
  apply mulVec_surjective_iff_rank_eq_card.mp; intro y; let k : ℂ := Fintype.card I
  have ne : k - 1 ≠ 0 := by
    dsimp [k]
    intro eq
    have h : (Fintype.card I:ℂ) = 1 := sub_eq_zero.mp eq; have one : Fintype.card I = 1 := by
      exact_mod_cast h
    omega
  let s := (∑ i, y i)/(k - 1)
  refine ⟨fun i => s - y i, ?_⟩
  funext i
  rw [clique_mv, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  change k * s - (∑ j, y j) - (s - y i) = y i; dsimp [s]; field_simp; ring

/-- **A partition certificate for the nonisolated graph.** Unused vertices may have no
part. Each part has a representative; two labels are adjacent exactly when both have parts
and the parts differ. If there is an edge, the labels without a part are precisely the isolates.

Source: Duan et al., [Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3), complete multipartite nonisolated graph. -/
@[expose] public def Parts (G : SimpleGraph V) (f : V → Option I) :=
    (∀ i, ∃ v, f v = some i) ∧ ∀ v w, G.Adj v w ↔ ∃ i j, f v = some i ∧ f w = some j ∧ i ≠ j

private def membership [DecidableEq I] (f : V → Option I) : Matrix I V ℂ := of
    (fun i v => if f v = some i then 1 else 0)

private lemma factor [Fintype I] [DecidableEq I] {G : SimpleGraph V} [DecidableRel G.Adj] {f :
    V → Option I} (h : Parts G f) : G.adjMatrix ℂ = (membership f)ᴴ * clique I * membership f := by
  classical
  ext v w
  change (if G.Adj v w then 1 else 0) = (∑ j, (∑ i, star
    (membership f i v) * clique I i j) * membership f j w)
  simp only [h.2]; cases a : f v with
  | none => simp [of_apply, membership, a]
  | some i => cases b : f w with
    | none => simp [of_apply, membership, a, b]
    | some j =>
      by_cases eq : i = j <;> simp [of_apply, membership, a, b, clique, adjMatrix_apply, top_adj,
        eq, eq_comm, Finset.sum_ite]

private lemma rank_parts [Fintype V] [Fintype I] {G : SimpleGraph V} [DecidableRel G.Adj] {f :
    V → Option I} (h : Parts G f) (two : 2 ≤ Fintype.card I) : (G.adjMatrix ℂ).rank =
      Fintype.card I := by
  classical
  -- One representative per part gives a full-rank principal submatrix.
  choose rep pick using h.1
  have sub : (G.adjMatrix ℂ).submatrix rep rep = clique I := by
    ext i j; simp [submatrix_apply, clique, adjMatrix_apply, h.2, pick, top_adj]
  apply le_antisymm
  · rw [factor h]; exact (rank_mul_le_right ..).trans (membership f).rank_le_card_height
  · rw [← clique_rank two, ← sub]; exact rank_submatrix_le ..

private lemma two_parts [Fintype I] {G : SimpleGraph V} {f : V → Option I} (h : Parts G f) {v w :
    V} (edge : G.Adj v w) : 2 ≤ Fintype.card I := by
  obtain ⟨i, j, _, _, ne⟩ := (h.2 v w).mp edge; exact Fintype.one_lt_card_iff.mpr ⟨i, j, ne⟩

/-- **Full inertia from a multipartite certificate.** If a graph with at least one edge
has `r` nonempty parts on its support and `n` vertices in total, its adjacency inertia is
`(1,r−1,n−r)`. In particular isolated vertices change only the zero count, and the part
sizes can be unequal. The rank is exactly the number of nonempty parts.

Source: J. H. Smith, *Symmetry and multiple eigenvalues of graphs*, Glasnik Mat. Ser. III 12(1) (1977) 3–8 (not read; unverified); Duan et al., [§1, pp. 1–2 and Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); exact inertia derived here. -/
public theorem inertia_of_parts [Fintype V] [DecidableEq V] [Finite I] {G :
    SimpleGraph V} [DecidableRel G.Adj] {f : V → Option I} (h : Parts G f) {v w : V}
      (edge : G.Adj v w) : inertia G = (1, Nat.card I - 1, Fintype.card V - Nat.card I) := by
  classical
  let _ := Fintype.ofFinite I
  have p := (pos_pull ((⊤ : SimpleGraph I).isHermitian_adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ) _
    (factor h)).trans (clique_pos_le I)
  change (inertia G).1 ≤ 1 at p
  have gt := pos_of_edge edge
  have all := counts G
  rw [rank_parts h (two_parts h edge)] at all; rw [Nat.card_eq_fintype_card]; apply Prod.ext
  · change (inertia G).1 = 1; omega
  · apply Prod.ext
    · change (inertia G).2.1 = Fintype.card I - 1; omega
    · exact all.2

/-- **Four-vertex adjacency obstructions.** Start with edges `01` and `23`, and allow vertex
`3` to see either, both, or neither of `0,1`. The resulting graphs are two disjoint edges,
the four-vertex path (either order), and the paw. No other edges are allowed.

Source: Duan et al., [Theorem 2.3 and Lemma 2.1, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); induced witnesses derived here. -/
@[expose] public def pattern (p q : Bool) : SimpleGraph (Fin 4) := fromRel (fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (p = true ∧ i = 0 ∧ j = 3) ∨ (q = true ∧ i = 1 ∧ j = 3))

private instance decPat (p q : Bool) : DecidableRel (pattern p q).Adj :=
    fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private lemma two_signs (d : Fin 4 → ℝ) (hs : ∑ j, d j = 0) (hp : ∏ j, d j = 1) : 1 <
    ({i | 0 < d i} : Set (Fin 4)).ncard := by
  classical
  by_contra! small; have sub := Set.ncard_le_one_iff_subsingleton.mp small
  have nz (j : Fin 4) : d j ≠ 0 := fun zj => one_ne_zero (hp.symm.trans (Finset.prod_eq_zero
    (mem_univ j) zj))
  obtain ⟨i, hi⟩ : ∃ j, 0 < d j := by
    by_contra! non; exact nz 0 ((sum_eq_zero_iff_of_nonpos (fun j _ => non j)).mp hs 0 (mem_univ _))
  let e := Equiv.swap (0 : Fin 4) i; have first : e 0 = i := Equiv.swap_apply_left ..
  have other {j : Fin 4} (ne : j ≠ 0) : d (e j) ≤ 0 := by
    apply le_of_not_gt; intro gt; exact ne (e.injective ((sub gt hi).trans first.symm))
  have h0 : 0 ≤ d (e 0) := first.symm ▸ hi.le
  have hn := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 (mul_nonneg_of_nonpos_of_nonpos (other
    (j := 1) (by decide)) (other (j := 2) (by decide)))) (other (j := 3) (by decide))
  have pr := (Equiv.prod_comp e d).trans hp
  simp only [Fin.prod_univ_four] at pr; nlinarith only [pr, hn]

private lemma pattern_count (p q : Bool) : inertia (pattern p q) = (2, 2, 0) := by
  classical
  let G := pattern p q; let h := G.isHermitian_adjMatrix ℂ; let d := h.eigenvalues
  have det : (G.adjMatrix ℂ).det = 1 := by
    cases p <;> cases q <;> norm_num [G, pattern, fromRel_adj, adjMatrix_apply,
      Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_succ, Fin.succAbove,
        submatrix_apply]
  have tr : (G.adjMatrix ℂ).trace = 0 := by simp [Matrix.trace, Matrix.diag, adjMatrix_apply]
  have hs := h.trace_eq_sum_eigenvalues; rw [tr] at hs; change (0:ℂ) = ∑ j, ((d j:ℝ):ℂ) at hs
  have sum : ∑ j, d j = 0 := by
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using
      congrArg Complex.re hs.symm
  have hp := h.det_eq_prod_eigenvalues; rw [det] at hp; change (1:ℂ) = ∏ j, ((d j:ℝ):ℂ) at hp
  have prod : ∏ j, d j = 1 := by exact_mod_cast hp.symm
  have nsum : ∑ j, -d j = 0 := by rw [sum_neg_distrib, sum, neg_zero]
  have nprod : ∏ j, -d j = 1 := by simp only [Fin.prod_univ_four] at prod ⊢; linarith
  have plus := two_signs d sum prod; have minus := two_signs (fun j => -d j) nsum nprod
  simp only [neg_pos] at minus
  change 1 < (inertia G).1 at plus
  change 1 < (inertia G).2.1 at minus
  have all := counts G
  have le := (G.adjMatrix ℂ).rank_le_card_width; simp only [Fintype.card_fin] at le all
  apply Prod.ext; · change (inertia G).1 = 2; omega
  apply Prod.ext; · change (inertia G).2.1 = 2; omega
  change (inertia G).2.2 = 0; omega

/-- **Inertia of the three obstructions.** Whichever optional edges are present, the
four-vertex pattern has two positive and two negative eigenvalues and no zeros. Its zero
trace and positive determinant rule out a one-sided spectrum or an odd number of negatives.

Source: Duan et al., [§2, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3), induced-subgraph inertia; exact four-vertex calculation derived here. -/
public theorem inertia_pattern (p q : Bool) [inst : DecidableRel (pattern p q).Adj] : inertia
    (pattern p q) = (2, 2, 0) := by
  have eq : inst = decPat p q := Subsingleton.elim ..; cases eq; exact pattern_count p q

private lemma bad_embed {G : SimpleGraph V} (no : ¬(G.induce G.support).IsCompleteMultipartite) :
    ∃ p q, Nonempty (pattern p q ↪g G) := by
  classical
  -- The nonneighbor of the edge lies in the support, so it has a fourth neighbor.
  obtain ⟨a, x, y, h⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite no
  obtain ⟨b, ab⟩ := G.mem_support.mp a.2
  have xy : G.Adj x.val y.val := h.adj
  have ax : ¬G.Adj a.val x.val := h.not_adj_fst; have ay : ¬G.Adj a.val y.val := h.not_adj_snd
  let e : Fin 4 → V := ![x.val, y.val, a.val, b]
  have xa : x.val ≠ a.val := fun eq => h.ne_fst (Subtype.ext eq.symm)
  have ya : y.val ≠ a.val := fun eq => h.ne_snd (Subtype.ext eq.symm)
  have xb : x.val ≠ b := fun eq => ax (eq.symm ▸ ab)
  have yb : y.val ≠ b := fun eq => ay (eq.symm ▸ ab)
  have rev {u v : V} (no : ¬G.Adj u v) : ¬G.Adj v u := fun ed => no ed.symm
  refine ⟨decide (G.Adj x.val b), decide (G.Adj y.val b),
    ⟨{toFun := e, inj' := ?_, map_rel_iff' := ?_}⟩⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [e, xy.ne, xy.ne.symm, Ne.symm xa, Ne.symm ya,
      Ne.symm xb, Ne.symm yb, ab.ne, ab.ne.symm]
  · intro i j
    change G.Adj (e i) (e j) ↔ (pattern _ _).Adj i j
    fin_cases i <;> fin_cases j <;> simp [e, pattern, fromRel_adj, xy, xy.symm, ab, ab.symm, ax,
      ay, rev ax, rev ay, G.adj_comm b]

section Graph
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma has_edge (ne : G ≠ ⊥) : ∃ a b, G.Adj a b := by
  by_contra! no; exact ne (by ext a b; simp [no])

private lemma empty_inertia (emp : G = ⊥) : inertia G = (0, 0, Fintype.card V) := by
  have rank : (G.adjMatrix ℂ).rank = 0 := by
    have eq : G.adjMatrix ℂ = 0 := by ext i j; simp [adjMatrix_apply, emp]
    rw [eq, rank_zero]
  have all := counts G; rw [rank] at all; apply Prod.ext; · change (inertia G).1 = 0; omega
  apply Prod.ext; · change (inertia G).2.1 = 0; omega
  simpa using all.2

/-- **Active part labels from adjacency rows.** Collect all distinct nonempty open
neighborhoods as finite sets of vertex labels. In a support that is complete multipartite,
each such row labels one nonempty independent part; the empty row is reserved for isolates.

Source: Duan et al., [Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); row certificate derived here. -/
@[expose] public def rows : Finset (Finset V) := (univ.image (fun v => G.neighborFinset v)).erase ∅

omit [DecidableEq V] in
private lemma active_iff (v : V) : G.neighborFinset v ≠ ∅ ↔ v ∈ G.support := by
  rw [← Finset.nonempty_iff_ne_empty, mem_support]; simp [Finset.Nonempty]

private lemma row_mem {v : V} (hv : G.neighborFinset v ≠ ∅) : G.neighborFinset v ∈ rows G :=
    mem_erase.mpr ⟨hv, mem_image_of_mem _ (mem_univ v)⟩

private def label (v : V) : Option (rows G) := if h :
    G.neighborFinset v ≠ ∅ then some ⟨_, row_mem G h⟩ else none

omit [DecidableEq V] in
private lemma eq_rows {u v : V} (h : (G.induce G.support).IsCompleteMultipartite) (hu :
    u ∈ G.support) (hv : v ∈ G.support) : G.neighborFinset u = G.neighborFinset v ↔ ¬G.Adj u v := by
  refine ⟨fun eq uv => ?_, fun no => ?_⟩
  · have m := (G.mem_neighborFinset u v).mpr uv
    rw [eq] at m; exact G.loopless.irrefl _ ((G.mem_neighborFinset v v).mp m)
  · ext w; simp only [mem_neighborFinset]; constructor
    · intro uw
      have hw := G.mem_support.mpr ⟨u, uw.symm⟩
      by_contra vw; exact h.trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ no vw uw
    · intro vw
      have hw := G.mem_support.mpr ⟨v, vw.symm⟩
      by_contra uw; exact h.trans ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ (fun e => no e.symm) uw vw

private lemma row_parts (h : (G.induce G.support).IsCompleteMultipartite) : Parts G (label G) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨ne, mem⟩ := mem_erase.mp hs
    obtain ⟨v, _, rfl⟩ := mem_image.mp mem; exact ⟨v, by simp [label, ne]⟩
  · intro v w; constructor
    · intro ed
      have vSup := G.mem_support.mpr ⟨w, ed⟩
      have wSup := G.mem_support.mpr ⟨v, ed.symm⟩
      have a := (active_iff G v).mpr vSup; have b := (active_iff G w).mpr wSup
      exact ⟨⟨_, row_mem G a⟩, ⟨_, row_mem G b⟩, by simp [label, a], by simp [label, b], fun eq =>
        (eq_rows G h vSup wSup).mp (congrArg Subtype.val eq) ed⟩
    · rintro ⟨i, j, vi, wj, diff⟩
      by_contra no; unfold label at vi wj; split at vi <;> split at wj <;> try contradiction
      rename_i hv hw
      apply diff; have eq := (eq_rows G h ((active_iff G _).mp hv) ((active_iff G _).mp hw)).mpr no
      cases vi; cases wj; exact Subtype.ext eq

/-- **Smith's full inertia, counted from the graph.** On a nonempty edge set, if the
induced graph on the support is complete multipartite, the numbers of positive, negative
and zero eigenvalues are `1`, `r−1` and `n−r`. Here `r` is computed as the number of
distinct nonempty neighborhoods, not the number of vertices of nonzero degree.

Source: J. H. Smith, *Symmetry and multiple eigenvalues of graphs*, Glasnik Mat. Ser. III 12(1) (1977) 3–8 (not read; unverified); Duan et al., [Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); negative index and nullity derived here. -/
public theorem inertia_of_multipartite (h : (G.induce G.support).IsCompleteMultipartite) (ne :
    G ≠ ⊥) : inertia G = (1, (rows G).card - 1, Fintype.card V - (rows G).card) := by
  obtain ⟨u, v, ed⟩ := has_edge G ne
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using inertia_of_parts (row_parts G h) ed

private lemma two_of_bad (h : ¬(G.induce G.support).IsCompleteMultipartite) : 2 ≤ (inertia G).1 :=
    by
  obtain ⟨p, q, ⟨e⟩⟩ := bad_embed h; have m := positive_mono e; rw [pattern_count] at m; exact m

/-- **Smith's one-positive-eigenvalue characterization.** A finite simple graph has
exactly one positive adjacency eigenvalue, counted with multiplicity, if and only if it has
an edge and its nonisolated vertices induce a complete multipartite graph. The explicit edge
condition excludes the edgeless and empty cases, for which the positive count is zero.

Source: J. H. Smith, *Symmetry and multiple eigenvalues of graphs*, Glasnik Mat. Ser. III 12(1) (1977) 3–8 (not read; unverified); Duan et al., [Theorem 2.3, p. 3 and the convention on parts on p. 2](https://arxiv.org/pdf/1805.09151v3#page=3). -/
public theorem positive_eq_one_iff : (inertia G).1 = 1 ↔ G ≠ ⊥ ∧
    (G.induce G.support).IsCompleteMultipartite := by
  constructor
  · intro one; refine ⟨fun emp => ?_, ?_⟩
    · rw [empty_inertia G emp] at one; contradiction
    · by_contra h; have two := two_of_bad G h; omega
  · rintro ⟨ne, h⟩; rw [inertia_of_multipartite G h ne]

/-- **Four-label obstruction to the spectral condition.** Having at least two positive
adjacency eigenvalues is equivalent to containing an induced two-edge matching, four-path
or paw. In the reverse direction the induced embedding must reflect adjacency as well as
preserve it. Some added edges keep the positive index at two, but adding all missing
edges gives a complete four-vertex graph with positive index one.

Source: Duan et al., [Lemma 2.1 and Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); explicit witness criterion derived here. -/
public theorem two_positive_iff : 2 ≤ (inertia G).1 ↔ ∃ p q, Nonempty (pattern p q ↪g G) := by
  constructor
  · intro two; apply bad_embed; intro h; by_cases emp : G = ⊥
    · rw [empty_inertia G emp] at two; contradiction
    · rw [inertia_of_multipartite G h emp] at two; contradiction
  · rintro ⟨p, q, ⟨e⟩⟩; have m := positive_mono e; rw [pattern_count] at m; exact m

/-- **Agreement with the actual real adjacency spectrum.** The ordered list of real
adjacency eigenvalues is the same whether the zero-one entries are regarded as real or
complex. Multiplicities, including those of zero, are preserved by scalar extension.

Source: Duan et al., [§1, p. 1](https://arxiv.org/pdf/1805.09151v3#page=1), ordinary adjacency spectrum; real/complex comparison derived here. -/
public theorem real_eigenvalues : (G.isHermitian_adjMatrix ℂ).eigenvalues =
    (G.isHermitian_adjMatrix ℝ).eigenvalues := by
  have eq : (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
    ext i j; by_cases h : G.Adj i j <;> simp [Matrix.map_apply, adjMatrix_apply, h]
  have char := Matrix.charpoly_map (G.adjMatrix ℝ) Complex.ofRealHom; rw [eq] at char
  have ordered : (G.isHermitian_adjMatrix ℂ).eigenvalues₀ =
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ := by
    apply List.ofFn_inj.mp
    rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, char,
        (G.isHermitian_adjMatrix ℝ).splits_charpoly.roots_map]
    simp
  unfold Matrix.IsHermitian.eigenvalues; rw [ordered]

/-- **Searchable four-label witnesses.** A tuple `(x,y,a,b)` consists of an edge `xy`, an
edge `ab`, and no edges from `a` to `x` or `y`. The other two bits may be arbitrary. These
conditions already imply that the four vertices are distinct in a loopless simple graph.

Source: Duan et al., [Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); finite obstruction test derived here. -/
@[expose] public def witnesses : Finset (V × V × V × V) := univ.filter (fun
    (x, y, a, b) => G.Adj x y ∧ G.Adj a b ∧ ¬G.Adj a x ∧ ¬G.Adj a y)

omit [DecidableEq V] in
private lemma witness_bad : (witnesses G).Nonempty ↔
  ¬(G.induce G.support).IsCompleteMultipartite := by
  constructor
  · rintro ⟨⟨x, y, a, b⟩, mem⟩ h; obtain ⟨xy, ab, ax, ay⟩ := (mem_filter.mp mem).2
    exact h.trans ⟨x, G.mem_support.mpr ⟨y, xy⟩⟩ ⟨a, G.mem_support.mpr ⟨b, ab⟩⟩ ⟨y,
      G.mem_support.mpr ⟨x, xy.symm⟩⟩ (fun e => ax e.symm) ay xy
  · intro no
    obtain ⟨a, x, y, h⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite no
    obtain ⟨b, ab⟩ := G.mem_support.mp a.2
    exact ⟨(x.val, y.val, a.val, b), mem_filter.mpr ⟨mem_univ _, h.adj, ab, h.not_adj_fst,
      h.not_adj_snd⟩⟩

/-- **Correctness of the obstruction search.** A surviving tuple is an exact certificate
for at least two positive eigenvalues. The converse ensures that every graph rejected by
the multipartite test on its nonisolated support has such a tuple on actual vertex labels.

Source: Duan et al., [Lemma 2.1 and Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); finite witness equivalence derived here. -/
public theorem witnesses_iff : (witnesses G).Nonempty ↔ 2 ≤ (inertia G).1 := by
  rw [witness_bad]; refine ⟨two_of_bad G, ?_⟩; intro two part; by_cases emp : G = ⊥
  · rw [empty_inertia G emp] at two; contradiction
  · rw [inertia_of_multipartite G part emp] at two; contradiction

/-- **Finite low-positive-index evaluator.** Return the complete inertia triple for an
edgeless graph or a graph whose support is complete multipartite. Otherwise return `none`:
there are at least two positive eigenvalues, and no full inertia is inferred in that case.

Source: J. H. Smith, *Symmetry and multiple eigenvalues of graphs*, Glasnik Mat. Ser. III 12(1) (1977) 3–8 (not read; unverified); Duan et al., [Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); finite evaluation from rows and obstruction witnesses. -/
@[expose] public def classify : Option (ℕ × ℕ × ℕ) := if G.edgeFinset = ∅ then some
    (0, 0, Fintype.card V) else if (witnesses G).Nonempty then none else some (1,
      (rows G).card - 1, Fintype.card V - (rows G).card)

/-- **Correctness of finite inertia classification.** The executable verdict is the
actual multiplicity-counted adjacency inertia when the positive index is at most one, and
`none` precisely when it is larger. The test needs no numerical eigenvalue comparison.

Source: Duan et al., [Theorem 2.3, p. 3](https://arxiv.org/pdf/1805.09151v3#page=3); certified spectral verdict derived here. -/
public theorem classify_spec : classify G = (if (inertia G).1 ≤ 1 then some
    (inertia G) else none) := by
  unfold classify; by_cases emp : G = ⊥
  · simp [G.edgeFinset_eq_empty.mpr emp, empty_inertia G emp]
  · have nz := mt G.edgeFinset_eq_empty.mp emp
    rw [ite_eq_right nz]; by_cases bad : (witnesses G).Nonempty
    · have two := two_of_bad G ((witness_bad G).mp bad)
      rw [ite_eq_left bad, ite_eq_right (by omega)]
    · have h := not_not.mp (mt (witness_bad G).mpr bad)
      rw [ite_eq_right bad, inertia_of_multipartite G h emp]; simp

end Graph
end SimpleGraph.SmithInertia
