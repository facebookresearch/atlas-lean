/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
import MathlibExt.Combinatorics.SimpleGraph.PathConsistency
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Rooted spanning forests and principal Laplacian minors

Apply the matrix-tree theorem after adjoining an apex adjacent to a prescribed set of
eligible roots. Removing it from a spanning tree leaves a forest with exactly one selected
root per component. Separating exact root sets from eligible root sets gives the principal
minor formula and then the multivariate determinant with independent diagonal weights.
-/

namespace SimpleGraph

open Finset Matrix Polynomial
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open MathlibExt.Combinatorics.SimpleGraph.PathConsistency (apexJoin)

variable {V : Type*}

/-- **A spanning forest with prescribed roots.** The forest uses all vertices of its host
and a subset of its edges. Each connected component contains exactly one vertex of the
given root set, including each isolated vertex as its own root.

Source: P. Chebotarev and E. Shamis, *Matrix-Forest Theorems*,
[§1 and §3, pp. 2–5](https://arxiv.org/pdf/math/0602575#page=5), for spanning rooted
forests. The bijection from the specified roots to components records the individual roots. -/
@[expose] public def IsForestWithRoots (G F : SimpleGraph V) (S : Finset V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ Function.Bijective (fun v : S => F.connectedComponentMk v)

/-- **Spanning forest count for one root set.** Count acyclic spanning subgraphs of a finite
simple graph with exactly one designated root per component and with precisely the specified
vertices designated. The choice of roots is not counted a second time. On arbitrary vertex types
the definition
uses natural cardinality, which is zero if the set of choices is infinite.

Source: P. Chebotarev and E. Shamis, *Matrix-Forest Theorems*,
[§3 and Appendix, pp. 4–6](https://arxiv.org/pdf/math/0602575#page=5), for indexing
forests by roots. Here the graph is simple and edges carry unit weight. -/
@[expose] public noncomputable def rootedForestCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card {F : SimpleGraph V // G.IsForestWithRoots F S}

-- Use the existing apex join, retaining only the permitted edges at the apex.
private def cone (F : SimpleGraph V) (S : Finset V) : SimpleGraph (Option V) :=
  (apexJoin F).deleteEdges ((fun v => s(none, some v)) '' (↑S : Set V)ᶜ)

private lemma interior (F : SimpleGraph V) (S : Finset V) (v w : V) :
    (cone F S).Adj (some v) (some w) ↔ F.Adj v w := by
  simp [cone, deleteEdges_adj, apexJoin]

private lemma spoke (F : SimpleGraph V) (S : Finset V) (v : V) :
    (cone F S).Adj none (some v) ↔ v ∈ S := by simp [cone, deleteEdges_adj, apexJoin]

private def inclusion (F : SimpleGraph V) (S : Finset V) : F ↪g cone F S where
  toFun := some
  inj' := Option.some_injective V
  map_rel_iff' := interior F S _ _

private lemma cone_le {F G : SimpleGraph V} {S T : Finset V} :
    cone F S ≤ cone G T ↔ F ≤ G ∧ S ⊆ T := by
  constructor
  · intro h; exact ⟨fun _ _ e => (interior ..).mp (h ((interior F S _ _).mpr e)),
      fun v hv => (spoke ..).mp (h ((spoke F S v).mpr hv))⟩
  · rintro ⟨le, sub⟩ x y h
    cases x <;> cases y
    · exact ((cone F S).irrefl h).elim
    · exact (spoke ..).mpr (sub ((spoke ..).mp h))
    · exact ((spoke ..).mpr (sub ((spoke ..).mp h.symm))).symm
    · exact (interior ..).mpr (le ((interior ..).mp h))

private lemma cone_connected (F : SimpleGraph V) (S : Finset V) :
    (cone F S).Connected ↔ Function.Surjective (fun v : S => F.connectedComponentMk v) := by
  let H := cone F S
  constructor
  · intro conn; apply ConnectedComponent.ind; intro v
    let seen : Option V → Prop := Option.elim' True (fun w => ∃ r : S, F.Reachable r w)
    have closed {x y : Option V} (h : H.Adj x y) (hx : seen x) : seen y := by
      cases y with
      | none => trivial
      | some w => cases x with
        | none => exact ⟨⟨w, (spoke ..).mp h⟩, .rfl⟩
        | some x => obtain ⟨r, hr⟩ := hx; exact ⟨r, hr.trans ((interior ..).mp h).reachable⟩
    have follow {y} (p : Relation.ReflTransGen H.Adj none y) : seen y := by
      induction p with
      | refl => trivial
      | tail _ e ih => exact closed e ih
    obtain ⟨r, hr⟩ := follow ((H.reachable_iff_reflTransGen ..).mp (conn none (some v)))
    exact ⟨r, ConnectedComponent.sound hr⟩
  · intro covers
    have path (v : Option V) : H.Reachable none v := by
      cases v with
      | none => exact .rfl
      | some v =>
        obtain ⟨r, hr⟩ := covers (F.connectedComponentMk v)
        exact ((spoke F S r).mpr r.prop).reachable.trans
          ((ConnectedComponent.exact hr).map (inclusion F S).toHom)
    exact ⟨fun u v => (path u).symm.trans (path v)⟩

variable [Fintype V] [DecidableEq V]

private def oldVerts : V ≃ {x : Option V // x ≠ none} :=
  Equiv.optionSubtype none ⟨Equiv.refl _, rfl⟩

omit [DecidableEq V] in
private lemma degree_none (F : SimpleGraph V) (S : Finset V) [DecidableRel (cone F S).Adj] :
    (cone F S).degree none = S.card := by
  classical
  have eq : (cone F S).neighborFinset none = S.map ⟨some, Option.some_injective V⟩ := by
    ext x; cases x <;> simp [spoke]
  rw [← card_neighborFinset_eq_degree, eq, card_map]

private lemma degree_some (F : SimpleGraph V) (S : Finset V) [DecidableRel F.Adj]
    [DecidableRel (cone F S).Adj] (v : V) :
    (cone F S).degree (some v) = F.degree v + if v ∈ S then 1 else 0 := by
  let b := (F.neighborFinset v).map ⟨some, Option.some_injective V⟩
  have eq : (cone F S).neighborFinset (some v) = if v ∈ S then insert none b else b := by
    ext x; cases x <;> by_cases hv : v ∈ S <;>
      simp [b, hv, interior, adj_comm (u := some v) (v := none), spoke]
  have no : none ∉ b := by simp [b]
  rw [← card_neighborFinset_eq_degree, eq]; by_cases hv : v ∈ S <;> simp [hv, no, b]

omit [Fintype V] [DecidableEq V] in
private lemma cone_edges [Finite V] (F : SimpleGraph V) (S : Finset V) :
    (cone F S).edgeSet.ncard = F.edgeSet.ncard + S.card := by
  classical
  let := Fintype.ofFinite V
  let H := cone F S
  let c : F ≃g H.induce {none}ᶜ := { oldVerts with map_rel_iff' := (interior F S _ _) }
  have h := H.card_edgeFinset_induce_compl_singleton none
  rw [H.card_edgeFinset_deleteIncidenceSet, ← c.card_edgeFinset_eq] at h
  have le : H.degree none ≤ H.edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]; exact card_le_card (H.incidenceFinset_subset _)
  have deg : H.degree none = S.card := degree_none F S
  change H.edgeSet.ncard = _
  rw [← H.coe_edgeFinset, ← F.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]; omega

omit [Fintype V] [DecidableEq V] in
private lemma cone_tree [Finite V] (F : SimpleGraph V) (S : Finset V) : (cone F S).IsTree ↔
    F.IsAcyclic ∧ Function.Bijective (fun v : S => F.connectedComponentMk v) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite F.ConnectedComponent
  let H := cone F S
  have size := cone_edges F S
  have cardOpt : Nat.card (Option V) = Nat.card V + 1 := by simp [Nat.card_eq_fintype_card]
  constructor
  · intro tree
    have ac := tree.isAcyclic.embedding (inclusion F S)
    have count := ac.ncard_edgeSet_add_card_connectedComponent
    have one := tree.ncard_edgeSet_add_one
    refine ⟨ac, (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨(cone_connected ..).mp tree.connected, ?_⟩⟩
    have sc : S.card = Nat.card F.ConnectedComponent := by omega
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using sc
  · rintro ⟨ac, bij⟩; apply isTree_iff_connected_and_card.mpr
    refine ⟨(cone_connected ..).mpr bij.surjective, ?_⟩
    have count := ac.ncard_edgeSet_add_card_connectedComponent
    have sc : S.card = Nat.card F.ConnectedComponent := by
      simpa [Nat.card_eq_fintype_card] using Fintype.card_of_bijective bij
    change (cone F S).edgeSet.ncard + 1 = _; omega


variable (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev rest (H : SimpleGraph (Option V)) := H.comap some
private noncomputable def spokes (H : SimpleGraph (Option V)) : Finset V := by
  classical exact univ.filter (fun v => H.Adj none (some v))

omit [DecidableEq V] in
private lemma rebuild (H : SimpleGraph (Option V)) : cone (rest H) (spokes H) = H := by
  classical
  ext x y; cases x <;> cases y
  · simp
  · simp [spoke, spokes]
  · rw [adj_comm, H.adj_comm, spoke]; simp [spokes]
  · exact interior ..

omit [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
private lemma tree_sum (T : Finset V) :
    numSpanningTrees (cone G T) = ∑ S ∈ T.powerset, G.rootedForestCount S := by
  classical
  let H := cone G T
  let forests (S : T.powerset) := {F : SimpleGraph V // G.IsForestWithRoots F S.val}
  let trees := {K : SimpleGraph (Option V) // K ≤ H ∧ K.IsTree}
  let f : (Σ S : T.powerset, forests S) → trees := fun ⟨⟨S, hS⟩, ⟨F, le, ac, bij⟩⟩ =>
    ⟨cone F S, cone_le.mpr ⟨le, mem_powerset.mp hS⟩, (cone_tree ..).mpr ⟨ac, bij⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨S, hS⟩, ⟨F, hF⟩⟩ ⟨⟨R, hR⟩, ⟨K, hK⟩⟩ eq
    have same : cone F S = cone K R := congrArg Subtype.val eq
    obtain ⟨fk, sr⟩ := cone_le.mp same.le; obtain ⟨kf, rs⟩ := cone_le.mp same.ge
    obtain rfl := le_antisymm fk kf; obtain rfl := Subset.antisymm sr rs; rfl
  have onto : Function.Surjective f := by
    rintro ⟨K, le, tree⟩; rw [← rebuild K] at le tree
    obtain ⟨sub, rs⟩ := cone_le.mp le
    obtain ⟨ac, bij⟩ := (cone_tree ..).mp tree
    exact ⟨⟨⟨spokes K, mem_powerset.mpr rs⟩, ⟨rest K, sub, ac, bij⟩⟩, Subtype.ext (rebuild K)⟩
  rw [numSpanningTrees_eq_card_trees]
  change Nat.card trees = _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩)]
  let (S : T.powerset) := Fintype.ofFinite (forests S)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact (sum_congr rfl (fun S _ => (Nat.card_eq_fintype_card (α := forests S)).symm)).trans
    (sum_coe_sort T.powerset (G.rootedForestCount ·))

private lemma eligible (T : Finset V) :
    (G.lapMatrix ℤ + diagonal (fun v => if v ∈ T then (1 : ℤ) else 0)).det =
      ∑ S ∈ T.powerset, (G.rootedForestCount S : ℤ) := by
  classical
  let H := cone G T
  let M : Matrix {x : Option V // x ≠ none} {x : Option V // x ≠ none} ℤ :=
    (H.lapMatrix ℤ).submatrix (Subtype.val : {x : Option V // x ≠ none} → _) Subtype.val
  have eq : M.submatrix oldVerts oldVerts =
      G.lapMatrix ℤ + diagonal (fun v => if v ∈ T then 1 else 0) := by
    ext i j
    change H.lapMatrix ℤ (some i) (some j) = _
    by_cases h : i = j
    · subst j; simp [lapMatrix, degMatrix, H, degree_some]
    · simp [lapMatrix, degMatrix, h, H, adjMatrix_apply, interior]
  rw [← eq, det_submatrix_equiv_self]
  have h := kirchhoff_matrix_tree_lapMatrix H none
  rw [tree_sum] at h
  simpa only [Nat.cast_sum] using h

private abbrev minor {R : Type*} [CommRing R] (M : Matrix V V R) (S : Finset V) :=
  (M.submatrix (Subtype.val : (Sᶜ : Finset V) → V) Subtype.val).det

-- Expand the diagonal shift in the rows, using the principal-minor identity for
-- a matrix completed with identity rows. Reindex by the deleted rather than retained rows.
private lemma expand_det {R : Type*} [CommRing R] (M : Matrix V V R) (z : V → R) :
    (M + diagonal z).det = ∑ S : Finset V, (∏ v ∈ S, z v) * minor M S := by
  classical
  let e : Finset V ≃ Finset V := ⟨compl, compl, compl_compl, compl_compl⟩
  change detRowAlternating (M.row + (diagonal z).row) = _
  rw [detRowAlternating.map_add_univ, ← e.sum_comp (fun S => (∏ v ∈ S, z v) * minor M S)]
  apply sum_congr rfl; intro S _
  have factor : S.piecewise M.row (diagonal z).row = fun i =>
      (if i ∈ S then 1 else z i) • (S.piecewise M.row (1 : Matrix V V R).row) i := by
    funext i j; by_cases h : i ∈ S <;>
      simp [Finset.piecewise, h, diagonal_apply, Matrix.one_apply, mul_ite]
  rw [factor, detRowAlternating.map_smul_univ]
  change (∏ i, if i ∈ S then 1 else z i) *
    (Matrix.of (S.piecewise M.row (1 : Matrix V V R).row)).det = (∏ i ∈ Sᶜ, z i) * minor M Sᶜ
  rw [det_piecewise_one_eq_submatrix_det]
  have minorEq : minor M Sᶜ = (M.submatrix (Subtype.val : S → V) Subtype.val).det :=
    congrArg (fun s : Finset V => (M.submatrix (Subtype.val : s → V) Subtype.val).det)
      (compl_compl S)
  rw [minorEq]; congr 1
  simp only [show ∀ i, (if i ∈ S then 1 else z i) = if i ∈ Sᶜ then z i else 1 from fun i => by simp]
  rw [prod_ite_mem, univ_inter]

private lemma indicator_expand {R : Type*} [CommRing R] (M : Matrix V V R) (T : Finset V) :
    (M + diagonal (fun v => if v ∈ T then (1 : R) else 0)).det = ∑ S ∈ T.powerset, minor M S := by
  rw [expand_det]
  have product (S : Finset V) : (∏ v ∈ S, if v ∈ T then (1 : R) else 0) =
      if S ⊆ T then 1 else 0 := by
    by_cases sub : S ⊆ T
    · rw [ite_eq_left sub]; apply prod_eq_one; intro v hv; simp [sub hv]
    · obtain ⟨v, hv, miss⟩ := not_subset.mp sub
      rw [ite_eq_right sub, prod_eq_zero hv (by simp [miss])]
  simp_rw [product, ite_mul, one_mul, zero_mul]; rw [← sum_filter]
  rw [show (univ.filter (fun S : Finset V => S ⊆ T)) = T.powerset from by ext; simp]

omit [Fintype V] [DecidableEq V] in
private lemma recover {R : Type*} [AddCancelCommMonoid R] {f g : Finset V → R}
    (h : ∀ T : Finset V, ∑ S ∈ T.powerset, f S = ∑ S ∈ T.powerset, g S)
    (S : Finset V) : f S = g S := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  have all := h S
  have self : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
  have rest : ∑ T ∈ S.powerset.erase S, f T = ∑ T ∈ S.powerset.erase S, g T := by
    apply sum_congr rfl; intro T ht
    exact ih T (Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp (mem_erase.mp ht).2, (mem_erase.mp ht).1⟩)
  rw [← sum_erase_add _ _ self, ← sum_erase_add _ _ self, rest] at all
  exact add_left_cancel all

/-- **Laplacian principal minors count forests with a specified root set.** For a finite
simple graph, delete from its integer Laplacian the rows and columns indexed by $S$.
The determinant is the number of spanning forests having exactly one vertex of $S$ in
each component. In particular, the full root set contributes one, including on zero vertices.

Source: P. Chebotarev and E. Shamis, *Matrix-Forest Theorems*, [Appendix, Lemma 3, p. 7](https://arxiv.org/pdf/math/0602575#page=7),
credited there to Fiedler and Sedláček. Here each undirected simple edge has unit weight;
the empty-vertex case uses the empty determinant convention. -/
public theorem lapMatrix_det_delete_roots (S : Finset V) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : (Sᶜ : Finset V) → V) Subtype.val).det =
      (G.rootedForestCount S : ℤ) := by
  change minor (G.lapMatrix ℤ) S = _
  apply recover; intro T; rw [← indicator_expand]; exact eligible G T

private lemma minor_cast {R : Type*} [CommRing R] (S : Finset V) :
    minor (G.lapMatrix R) S = (G.rootedForestCount S : R) := by
  have eq := congrArg (Int.castRingHom R) (G.lapMatrix_det_delete_roots S)
  have mat : ((G.lapMatrix ℤ).map (Int.castRingHom R)) = G.lapMatrix R := by
    ext i j; by_cases ne : i = j <;> simp [lapMatrix, degMatrix, adjMatrix_apply, ne]
  rw [RingHom.map_det_submatrix, mat] at eq
  simpa only [Int.coe_castRingHom, Int.cast_natCast] using eq

/-- **Matrix-forest determinant with independent vertex weights.** Let $G$ be a finite
simple graph and assign each vertex a weight in any commutative ring. Add these weights
to the diagonal of the unit-edge Laplacian. The determinant sums one term per rooted
spanning forest, the product of the weights of its roots. No positivity or invertibility
of the weights is required.

Sources: P. Chebotarev and E. Shamis, *Matrix-Forest Theorems*, [Theorem 5, p. 5, and Appendix, Lemmas 3–4, p. 7](https://arxiv.org/pdf/math/0602575#page=5),
for the total forest determinant and the scalar characteristic-polynomial coefficients.
L. Avena and A. Gaudillière, *Random spanning forests, Markov matrix spectra and well
distributed points*, arXiv:1310.1723v4, Theorem 3.1, (3.1), p. 13, with the weights (1.12),
p. 4 (not read; unverified). Avena and Gaudillière state the identity for killing rates in
$[0,\infty]$; this declaration states it for weights in any commutative ring. -/
public theorem matrixForest_det {R : Type*} [CommRing R] (z : V → R) :
    (G.lapMatrix R + diagonal z).det =
      ∑ S : Finset V, (G.rootedForestCount S : R) * ∏ v ∈ S, z v := by
  rw [expand_det]; apply sum_congr rfl; intro S _; rw [minor_cast, mul_comm]

/-- **Counting all rooted spanning forests by a single determinant.** In a finite simple
graph, the determinant of the identity plus the integer Laplacian counts all pairs of a
spanning forest and a root set meeting every component once.

Source: P. Chebotarev and E. Shamis, *Matrix-Forest Theorems*,
[Theorem 5, p. 5](https://arxiv.org/pdf/math/0602575#page=5), specialized to unit edges. -/
public theorem det_one_add_lapMatrix_rootedForests :
    (1 + G.lapMatrix ℤ).det = ∑ S : Finset V, (G.rootedForestCount S : ℤ) := by
  simpa [add_comm] using matrixForest_det G (fun _ => (1 : ℤ))

/-- **The Laplacian polynomial counts rooted forests by number of components.** For a
finite simple graph and a natural number $k$, the coefficient of $X^k$ in $\det(L+XI)$
counts spanning rooted forests with exactly $k$ components, as a sum over $k$-element
root sets. This includes $k=0$ and indices larger than the number of vertices.

Source: P. Chebotarev and E. Shamis, *Matrix-Forest Theorems*,
[Appendix, Lemma 4, p. 7](https://arxiv.org/pdf/math/0602575#page=7), with its undirected
specialization described on p. 6. -/
public theorem matrixForest_coeff (k : ℕ) :
    ((G.lapMatrix ℤ[X] + diagonal (fun _ => Polynomial.X)).det).coeff k =
      ∑ S ∈ (univ : Finset V).powersetCard k, (G.rootedForestCount S : ℤ) := by
  rw [matrixForest_det, Polynomial.finsetSum_coeff]
  have coeff (S : Finset V) : ((G.rootedForestCount S : ℤ[X]) * ∏ _ ∈ S, Polynomial.X).coeff k =
      if S.card = k then (G.rootedForestCount S : ℤ) else 0 := by
    have cast : (G.rootedForestCount S : ℤ[X]) = Polynomial.C (G.rootedForestCount S : ℤ) := by simp
    rw [prod_const, cast]
    simp [Polynomial.coeff_X_pow, eq_comm]
  simp_rw [coeff]; rw [← sum_filter]
  congr 1; ext S; simp


/-- **Root inclusion with independent weights and no division.** Assign vertex weights in a
commutative ring to the roots of spanning forests of a finite simple graph. The total weight
of the forests whose root set contains $S$ equals the product of the weights on $S$ times
the principal minor of $L+\operatorname{diag}(z)$ obtained by deleting $S$. The identity
remains valid when the partition function or some vertex weights vanish.

Source: L. Avena and A. Gaudillière, *Random spanning forests, Markov matrix spectra and
well distributed points*, [Theorem 3.4, (3.17), p. 15](https://arxiv.org/pdf/1310.1723#page=15),
for probabilistic root inclusion. The division-free commutative-ring formulation is derived here. -/
public theorem matrixForest_required_roots {R : Type*} [CommRing R] (z : V → R) (S : Finset V) :
    (∏ v ∈ S, z v) * ((G.lapMatrix R + diagonal z).submatrix
      (Subtype.val : (Sᶜ : Finset V) → V) Subtype.val).det =
      ∑ U ∈ (univ.filter fun U : Finset V => S ⊆ U),
        (G.rootedForestCount U : R) * ∏ v ∈ U, z v := by
  rw [sum_filter]; change (∏ v ∈ S, z v) * minor (G.lapMatrix R + diagonal z) S = _
  apply recover (f := fun S : Finset V => (∏ v ∈ S, z v) * minor (G.lapMatrix R + diagonal z) S)
    (g := fun S => ∑ U : Finset V, if S ⊆ U then (G.rootedForestCount U : R) * ∏ v ∈ U, z v else 0)
  intro T
  let bump (v : V) := if v ∈ T then z v else 0
  let base := G.lapMatrix R + diagonal z
  have mat : base + diagonal bump = G.lapMatrix R + diagonal (fun v => z v + bump v) := by
    dsimp [base]; rw [add_assoc, Matrix.diagonal_add]
  have lhs := expand_det base bump
  have terms (U : Finset V) : (∏ v ∈ U, bump v) = if U ⊆ T then ∏ v ∈ U, z v else 0 := by
    by_cases sub : U ⊆ T
    · rw [ite_eq_left sub]; exact prod_congr rfl (fun v hv => by simp [bump, sub hv])
    · obtain ⟨v, hv, no⟩ := not_subset.mp sub
      rw [ite_eq_right sub, prod_eq_zero hv (by simp [bump, no])]
  simp_rw [terms, ite_mul, zero_mul] at lhs; rw [← sum_filter] at lhs
  rw [show (univ.filter fun U : Finset V => U ⊆ T) = T.powerset by ext; simp] at lhs
  rw [← lhs, mat, matrixForest_det, sum_comm (s := T.powerset)]
  apply sum_congr rfl; intro U _
  have split (v) : z v + bump v = z v * (if v ∈ T then 2 else 1) := by
    by_cases h : v ∈ T <;> simp [bump, h]; ring
  simp_rw [split]; rw [prod_mul_distrib, Finset.prod_ite_mem, prod_const, ← sum_filter]
  rw [show T.powerset.filter (fun X => X ⊆ U) = (U ∩ T).powerset by
    ext X; simp [subset_inter_iff, and_comm]]
  rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

private lemma total_pos : 0 < (G.lapMatrix ℚ + 1).det := by
  have mat := matrixForest_det G (fun _ => (1 : ℚ))
  simp only [diagonal_one, prod_const_one, mul_one] at mat
  rw [mat]
  have all : (G.rootedForestCount univ : ℚ) = 1 := by
    rw [← minor_cast G]
    change ((G.lapMatrix ℚ).submatrix
      (Subtype.val : ((univ : Finset V)ᶜ : Finset V) → V) Subtype.val).det = 1
    have : IsEmpty (((univ : Finset V)ᶜ : Finset V)) := ⟨fun v => by simpa using v.prop⟩
    simp
  apply lt_of_lt_of_le (b := (G.rootedForestCount univ : ℚ)) (by rw [all]; norm_num)
  exact single_le_sum (f := fun T => (G.rootedForestCount T : ℚ)) (fun _ _ => Nat.cast_nonneg _)
    (mem_univ _)

-- Jacobi's complementary minor identity here needs only row replacement. A matrix with
-- identity rows on S and M rows elsewhere becomes its complementary replacement on
-- multiplying on the right by M⁻¹.
private lemma complement_inverse (M : Matrix V V ℚ) (unit : IsUnit M.det) (S : Finset V) :
    minor M S = M.det * (M⁻¹.submatrix (Subtype.val : S → V) Subtype.val).det := by
  let B : Matrix V V ℚ := Matrix.of (Sᶜ.piecewise M.row (1 : Matrix V V ℚ).row)
  have eq : B * M⁻¹ = Matrix.of (S.piecewise M⁻¹.row (1 : Matrix V V ℚ).row) := by
    ext i j; by_cases h : i ∈ S
    · change ∑ k, B i k * M⁻¹ k j = _
      simpa [B, Finset.piecewise, h, Matrix.mul_apply] using
        congrFun (congrFun (one_mul M⁻¹) i) j
    · change ∑ k, B i k * M⁻¹ k j = _
      simpa [B, Finset.piecewise, h, Matrix.mul_apply] using
        congrFun (congrFun (M.mul_nonsing_inv unit) i) j
  have det := congrArg Matrix.det eq
  rw [det_mul, show B.det = minor M S from det_piecewise_one_eq_submatrix_det ..,
    det_piecewise_one_eq_submatrix_det, det_nonsing_inv] at det
  rw [← det, Ring.inverse_eq_inv]; field_simp [unit.ne_zero]

/-- **Root-weighted inclusion determinants.** Give each vertex of a finite simple graph a
rational weight $z_v$, and weight a rooted forest by the product of its root weights. If
the total weight is nonzero, the fraction of weight on forests containing every vertex of
$S$ as a root is $\bigl(\prod_{v\in S}z_v\bigr)\det((L+\operatorname{diag}z)^{-1}[S,S])$.
With signed weights this is an algebraic ratio, not necessarily a probability.

Source: L. Avena and A. Gaudillière, *Random spanning forests, Markov matrix spectra and
well distributed points*, [Theorem 3.4, (3.17), p. 15](https://arxiv.org/pdf/1310.1723#page=15),
for the root-process determinant with killing rates. The signed rational extension under a
nonzero-total-weight assumption is proved here. -/
public theorem matrixForest_weighted_root_inclusion (z : V → ℚ) (S : Finset V)
    (nonzero : (∑ U : Finset V, (G.rootedForestCount U : ℚ) * ∏ v ∈ U, z v) ≠ 0) :
    (∑ U ∈ (univ.filter fun U : Finset V => S ⊆ U),
      (G.rootedForestCount U : ℚ) * ∏ v ∈ U, z v) /
      (∑ U : Finset V, (G.rootedForestCount U : ℚ) * ∏ v ∈ U, z v) =
      (∏ v ∈ S, z v) * (((G.lapMatrix ℚ + diagonal z)⁻¹).submatrix
        (Subtype.val : S → V) Subtype.val).det := by
  let M := G.lapMatrix ℚ + diagonal z
  have hz : M.det ≠ 0 := (G.matrixForest_det z).trans_ne nonzero
  rw [← G.matrixForest_required_roots z S, ← G.matrixForest_det z, div_eq_iff hz]
  change (∏ v ∈ S, z v) * minor M S = _
  rw [complement_inverse M (isUnit_iff_ne_zero.mpr hz) S]; ring

/-- **Principal minors of the inverse give root inclusion probabilities.**
Choose uniformly among rooted spanning forests of a finite simple graph (each forest-root
pair has equal weight). For every vertex subset $S$, the probability that *all* vertices
of $S$ are roots is the principal minor indexed by $S$ of $(L+I)^{-1}$. The left side is
the exact rational ratio of the two finite counts. This is inclusion, not the probability
that the entire root set equals $S$.

Source: L. Avena and A. Gaudillière, *Random spanning forests, Markov matrix spectra and
well distributed points*, [Theorem 3.4, (3.17), p. 15](https://arxiv.org/pdf/1310.1723#page=15),
with symmetric unit edge rates and unit killing rate, and the positive Laplacian convention. -/
public theorem matrixForest_root_inclusion (S : Finset V) :
    (∑ R ∈ (univ.filter fun R : Finset V => S ⊆ R), (G.rootedForestCount R : ℚ)) /
      (∑ R : Finset V, (G.rootedForestCount R : ℚ)) =
      (((G.lapMatrix ℚ + 1)⁻¹).submatrix (Subtype.val : S → V) Subtype.val).det := by
  have nz := (total_pos G).ne'
  have Z := G.matrixForest_det (fun _ => (1 : ℚ))
  simp only [diagonal_one, prod_const_one, mul_one] at Z
  simpa only [diagonal_one, prod_const_one, one_mul, mul_one] using
    G.matrixForest_weighted_root_inclusion (fun _ => 1) S (by simpa [← Z] using nz)

end SimpleGraph
