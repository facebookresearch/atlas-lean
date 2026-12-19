/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option

/-!
# Critical groups at a separating vertex

Use `none` for the vertex at which two rooted graphs meet. Chips away from it are free
integer coordinates; its coefficient in a degree-zero divisor is forced by their sum.
-/

namespace SimpleGraph.CutVertex
open Matrix Finset MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
variable {I J : Type*}

/-- **One-vertex sum of two rooted graphs.** Identify the two vertices named `none`.
Each summand retains its edges and distinct summands have no edges between nonroot vertices.

Source: Gaudet, Jensen, Ranganathan, Wawrykow and Weisman, [*Realization of Groups with Pairing as Jacobians of Finite Graphs*, §2.3, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4). -/
@[expose] public def join (G : SimpleGraph (Option I)) (H : SimpleGraph (Option J)) :
    SimpleGraph (Option (I ⊕ J)) where
  Adj u v := match u, v with
  | none, none => False
  | none, some (.inl i) => G.Adj none (some i)
  | none, some (.inr j) => H.Adj none (some j)
  | some (.inl i), none => G.Adj (some i) none
  | some (.inr j), none => H.Adj (some j) none
  | some (.inl i), some (.inl j) => G.Adj (some i) (some j)
  | some (.inr i), some (.inr j) => H.Adj (some i) (some j)
  | _, _ => False
  symm := ⟨by
    rintro (_ | (i | j)) (_ | (k | l)) h <;>
      first | exact h | exact G.symm.symm _ _ h | exact H.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (_ | (i | j)) h <;>
      first | exact h | exact G.loopless.irrefl _ h | exact H.loopless.irrefl _ h⟩

public instance instDecidableJoin (G : SimpleGraph (Option I)) (H : SimpleGraph (Option J))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (join G H).Adj := by
  rintro (_ | (i | j)) (_ | (k | l)) <;> unfold join <;> dsimp <;> infer_instance

variable [Fintype I] [DecidableEq I] (G : SimpleGraph (Option I)) [DecidableRel G.Adj]

/-- **Grounded firing matrix.** Index the existing integer reduced Laplacian at `none`
by the remaining vertices, sending $i$ to `some i`. Its image is the lattice of principal
chip configurations in sink coordinates.

Source: Gaudet et al., [§2.1, p. 3](https://arxiv.org/pdf/1410.5144v2#page=3), for the integral firing operator and principal divisors. -/
@[expose] public def ground : Matrix I I ℤ :=
  (reducedLaplacian G none).submatrix (fun i => ⟨some i, by simp⟩) (fun i => ⟨some i, by simp⟩)

/-- **Divisor classes in sink coordinates.** Quotient the free abelian group on the nonsink
vertices by integer firings of the grounded matrix. For a connected graph this is the
critical group. On a disconnected graph the quotient need not be finite.

Source: Gaudet et al., [§2.1, p. 3](https://arxiv.org/pdf/1410.5144v2#page=3), defining the Jacobian by degree-zero divisors modulo principal divisors.
The sink-coordinate form is defined here; `full_firing_iff` relates it to that definition. -/
public abbrev Classes := (I → ℤ) ⧸ LinearMap.range (ground G).mulVecLin

variable [Fintype J] [DecidableEq J] (H : SimpleGraph (Option J)) [DecidableRel H.Adj]

omit [DecidableEq I] [DecidableEq J] in
private lemma degree_left (i : I) : (join G H).degree (some (.inl i)) = G.degree (some i) := by
  have eq := (join G H).degree_eq_sum_if_adj (R := ℕ) (some (.inl i))
  have rhs := G.degree_eq_sum_if_adj (R := ℕ) (some i)
  simp only [Nat.cast_id, Fintype.sum_option, Fintype.sum_sum_type] at eq rhs
  rw [eq, rhs]; simp [join]
omit [DecidableEq I] [DecidableEq J] in
private lemma degree_right (j : J) : (join G H).degree (some (.inr j)) = H.degree (some j) := by
  have eq := (join G H).degree_eq_sum_if_adj (R := ℕ) (some (.inr j))
  have rhs := H.degree_eq_sum_if_adj (R := ℕ) (some j)
  simp only [Nat.cast_id, Fintype.sum_option, Fintype.sum_sum_type] at eq rhs
  rw [eq, rhs]; simp [join]

/-- **Reduced Laplacian at the joint vertex.** Deleting the common vertex of a one-vertex
sum gives a block diagonal matrix with the two original reduced Laplacians as blocks.
The degrees on the diagonals still count edges to the common vertex.

Source: Gaudet et al., [§2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4), for the corresponding decomposition of principal divisors. -/
public theorem ground_join : ground (join G H) = fromBlocks (ground G) 0 0 (ground H) := by
  ext (i | j) (k | l) <;>
    simp [ground, reducedLaplacian, laplacianInt, degree_left, degree_right, fromBlocks] <;>
    simp [join]

private lemma fires (x : I ⊕ J → ℤ) :
    (ground (join G H)) *ᵥ x = Sum.elim ((ground G) *ᵥ (x ∘ Sum.inl))
      ((ground H) *ᵥ (x ∘ Sum.inr)) := by
  rw [ground_join]; funext i; cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private def restrictClasses : ((I ⊕ J) → ℤ) →ₗ[ℤ] Classes G × Classes H :=
  ((LinearMap.range (ground G).mulVecLin).mkQ.prodMap
    (LinearMap.range (ground H).mulVecLin).mkQ).comp
      (LinearEquiv.sumArrowLequivProdArrow I J ℤ ℤ).toLinearMap

private lemma restrict_surj : Function.Surjective (restrictClasses G H) := by
  rintro ⟨a, b⟩; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b; exact ⟨Sum.elim x y, rfl⟩
private lemma restrict_ker : LinearMap.ker (restrictClasses G H) =
    LinearMap.range (ground (join G H)).mulVecLin := by
  ext x; change (restrictClasses G H x = 0) ↔ ∃ y, (ground (join G H)) *ᵥ y = x
  change ((Submodule.Quotient.mk (x ∘ Sum.inl) : Classes G),
    (Submodule.Quotient.mk (x ∘ Sum.inr) : Classes H)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨u, e⟩, ⟨v, f⟩⟩; refine ⟨Sum.elim u v, ?_⟩; rw [fires]; funext i
    cases i with | inl i => exact congrFun e i | inr j => exact congrFun f j
  · rintro ⟨y, rfl⟩; rw [fires]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **Cut-vertex decomposition of the critical group.** Restricting chips to the two sets of
nonroot vertices induces an integral linear isomorphism from the classes on their one-vertex
sum to the product of the component class groups. This is a splitting of the groups, not
only a product formula for their orders. The quotient identity also holds without connectedness.

Source: Gaudet et al., [§2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4), for the group decomposition of a wedge. The paper's graphs are connected; the
version without connectedness, and the restriction map as the isomorphism, are proved here. -/
public noncomputable def decompose : Classes (join G H) ≃ₗ[ℤ] Classes G × Classes H :=
  (Submodule.quotEquivOfEq _ _ (restrict_ker G H).symm).trans
    ((restrictClasses G H).quotKerEquivOfSurjective (restrict_surj G H))

/-- **Restriction on divisor representatives.** Under the cut-vertex isomorphism the class
of a chip vector maps to the classes of its two coordinate restrictions.

Source: Gaudet et al., [§2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4). -/
public theorem decompose_mk (x : I ⊕ J → ℤ) : decompose G H (Submodule.Quotient.mk x) =
    (Submodule.Quotient.mk (x ∘ Sum.inl), Submodule.Quotient.mk (x ∘ Sum.inr)) := by
  unfold decompose
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

private lemma ground_eq (i j : I) : ground G i j = G.lapMatrix ℤ (some i) (some j) := by
  simp [ground, reducedLaplacian_eq_lapMatrix_submatrix]

private lemma normal_potential (f : Option I → ℤ) (i : I) :
    (G.lapMatrix ℤ *ᵥ f) (some i) = (ground G *ᵥ fun j => f (some j) - f none) i := by
  let L := G.lapMatrix ℤ
  have row := congrFun (G.lapMatrix_mulVec_one_eq_zero ℤ) (some i)
  change (∑ j, L (some i) j * (1 : Option I → ℤ) j) = 0 at row
  simp only [Fintype.sum_option, Pi.one_apply, mul_one] at row
  simp only [mulVec, dotProduct, Fintype.sum_option, ground_eq, mul_sub, sum_sub_distrib, ← sum_mul]
  change L (some i) none * _ + _ = _ - (∑ j, L (some i) (some j)) * _
  have z : L (some i) none = -(∑ j, L (some i) (some j)) := by omega
  rw [z, neg_mul]; ring

private lemma sum_firing (f : Option I → ℤ) : ∑ i, (G.lapMatrix ℤ *ᵥ f) i = 0 := by
  have h : (1 : Option I → ℤ) ᵥ* G.lapMatrix ℤ = 0 := by
    rw [← mulVec_transpose, (G.isSymm_lapMatrix ℤ).eq]; exact G.lapMatrix_mulVec_one_eq_zero ℤ
  simpa [← one_dotProduct] using (show (1 : Option I → ℤ) ⬝ᵥ (G.lapMatrix ℤ *ᵥ f) = 0 by
    rw [dotProduct_mulVec, h, zero_dotProduct])

/-- **Comparison with full divisors.** Two integral divisors on all vertices differ by a full
Laplacian firing exactly when they have equal degree and the same nonsink class. In particular
on degree-zero divisors the grounded quotient gives precisely ordinary divisor equivalence.

Source: Gaudet et al., [§2.1, p. 3 and §2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=3), for
divisor equivalence. The comparison with the grounded quotient is not stated there and is
proved here. -/
public theorem full_firing_iff (d e : Option I → ℤ) :
    (∃ f, G.lapMatrix ℤ *ᵥ f = d - e) ↔ (∑ i, d i) = ∑ i, e i ∧
      (Submodule.Quotient.mk (d ∘ some) : Classes G) = Submodule.Quotient.mk (e ∘ some) := by
  rw [Submodule.Quotient.eq]; constructor
  · rintro ⟨f, eq⟩; have sum := sum_firing G f; rw [eq] at sum
    exact ⟨by simpa [sum_sub_distrib, sub_eq_zero] using sum,
      ⟨fun j => f (some j) - f none,
       funext fun i => (normal_potential G f i).symm.trans (congrFun eq _)⟩⟩
  · rintro ⟨deg, f, hf⟩; let a : Option I → ℤ := Option.elim' 0 f
    have entry (i : I) : (G.lapMatrix ℤ *ᵥ a) (some i) = (d - e) (some i) := by
      rw [normal_potential]; simpa [a] using congrFun hf i
    refine ⟨a, funext fun v => ?_⟩; cases v with
    | some i => exact entry i
    | none =>
      have h := sum_firing G a
      rw [Fintype.sum_option] at h deg; simp_rw [entry] at h
      simp only [Pi.sub_apply, sum_sub_distrib] at h ⊢; rw [Fintype.sum_option] at deg; omega

private def nonsinks (I : Type*) : I ≃ {v : Option I // v ≠ none} where
  toFun i := ⟨some i, by simp⟩
  invFun v := v.val.get (Option.isSome_iff_ne_none.mpr v.prop)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(_ | i), h⟩
    · exact (h rfl).elim
    · rfl

private lemma ground_det : (ground G).det = (numSpanningTrees G : ℤ) := by
  change ((reducedLaplacian G none).submatrix (nonsinks I) (nonsinks I)).det = _
  rw [det_submatrix_equiv_self, kirchhoff_matrix_tree_of_root]

omit [DecidableEq I] [DecidableEq J] in
/-- **Spanning trees of the one-vertex sum.** Its spanning-tree count is the product of
the two counts, including zero when a summand is disconnected.

Source: Gaudet et al., [§2.1, p. 3 and §2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=3), for the tree count of connected Jacobians and their product. The product formula, including
the zero case for a disconnected summand, is proved here from the matrix-tree theorem. -/
public theorem tree_product :
    numSpanningTrees (join G H) = numSpanningTrees G * numSpanningTrees H := by
  classical
  have eq := ground_det (join G H)
  rw [ground_join, det_fromBlocks_zero₁₂, ground_det, ground_det] at eq
  exact_mod_cast eq.symm

private lemma unitQ (conn : G.Connected) : IsUnit ((ground G).map (Int.castRingHom ℚ)).det := by
  change IsUnit (((Int.castRingHom ℚ).mapMatrix (ground G)).det)
  rw [← RingHom.map_det, ground_det, isUnit_iff_ne_zero, numSpanningTrees_eq_card_trees]
  obtain ⟨T, le, tree⟩ := conn.exists_isTree_le
  have : Nonempty {T : SimpleGraph (Option I) // T ≤ G ∧ T.IsTree} := ⟨T, le, tree⟩
  simp only [map_natCast]
  exact_mod_cast (Nat.card_pos.ne' : Nat.card {T : SimpleGraph (Option I) // T ≤ G ∧ T.IsTree} ≠ 0)

private abbrev rat (x : I → ℤ) : I → ℚ := (Int.castRingHom ℚ) ∘ x
private abbrev qground := (ground G).map (Int.castRingHom ℚ)
private lemma cast_firing (x : I → ℤ) : rat (ground G *ᵥ x) = qground G *ᵥ rat x :=
  funext (RingHom.map_mulVec (Int.castRingHom ℚ) _ _)
private lemma symQ : (qground G).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j
  change ((ground G j i : ℤ) : ℚ) = (ground G i j : ℤ)
  rw [ground_eq, ground_eq, (G.isSymm_lapMatrix ℤ).apply]
omit [Fintype I] [DecidableEq I] in
private lemma rat_add (x y : I → ℤ) : rat (x + y) = rat x + rat y := funext fun _ => Int.cast_add ..
omit [Fintype I] [DecidableEq I] in
private lemma rat_smul (a : ℤ) (x : I → ℤ) : rat (a • x) = a • rat x := by
  funext i; change ((a * x i : ℤ) : ℚ) = a • (x i : ℚ); simp
private noncomputable def raw : (I → ℤ) →ₗ[ℤ] (I → ℤ) →ₗ[ℤ] AddCircle (1 : ℚ) :=
  LinearMap.mk₂ ℤ (fun x y => ((rat x ⬝ᵥ ((qground G)⁻¹ *ᵥ rat y) : ℚ) : AddCircle (1 : ℚ)))
    (fun x y z => by rw [rat_add, add_dotProduct, AddCircle.coe_add])
    (fun a x y => by rw [rat_smul, smul_dotProduct, AddCircle.coe_zsmul])
    (fun x y z => by rw [rat_add, mulVec_add, dotProduct_add, AddCircle.coe_add])
    (fun a x y => by rw [rat_smul, mulVec_smul, dotProduct_smul, AddCircle.coe_zsmul])
private lemma raw_sym (x y : I → ℤ) : raw G x y = raw G y x := by
  unfold raw; simp only [LinearMap.mk₂_apply]; congr 1
  simpa only [(symQ G).inv.eq] using dotProduct_transpose_mulVec (qground G)⁻¹ (rat x) (rat y)
private lemma raw_principal (h : IsUnit (qground G).det) (x z : I → ℤ) :
    raw G x (ground G *ᵥ z) = 0 := by
  change ((rat x ⬝ᵥ ((qground G)⁻¹ *ᵥ rat (ground G *ᵥ z)) : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [cast_firing, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec, AddCircle.coe_eq_zero_iff]
  exact ⟨x ⬝ᵥ z, by rw [zsmul_eq_mul, mul_one]; exact (Int.castRingHom ℚ).map_dotProduct x z⟩

/-- **Monodromy pairing on critical classes.** On a finite connected rooted graph, the
rational inverse of the grounded Laplacian induces an integral bilinear pairing on divisor
classes with values in the rationals modulo the integers.

Source: Gaudet et al., [§2.1, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4), for the monodromy pairing using a potential for a multiple of a divisor. The
formulation through the rational inverse of the grounded Laplacian is defined here. -/
public noncomputable def pairing (c : G.Connected) :
    Classes G →ₗ[ℤ] Classes G →ₗ[ℤ] AddCircle (1 : ℚ) :=
  (raw G).liftQ₂ _ _ (by
    rintro _ ⟨z, rfl⟩; apply LinearMap.ext; intro y
    exact (raw_sym G _ y).trans (raw_principal G (unitQ G c) y z))
    (by rintro _ ⟨z, rfl⟩; apply LinearMap.ext; intro x; exact raw_principal G (unitQ G c) x z)

/-- **Symmetry of the monodromy pairing.** Interchanging two divisor classes does not
change the value in the rationals modulo the integers.

Source: Gaudet et al., [p. 1](https://arxiv.org/pdf/1410.5144v2#page=1), which states that
the pairing is symmetric (citing earlier work), and [§2.1, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4)
for its definition. Symmetry is proved here. -/
public theorem pairing_comm (c : G.Connected) (x y : Classes G) :
    pairing G c x y = pairing G c y x := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  exact raw_sym G x y

/-- **Potential formula on representatives.** If an integral firing of $f$ produces $mD$
with $m\ne0$, pairing $D$ with $E$ gives the rational number $E\cdot f/m$ modulo one.

Source: Gaudet et al., [§2.1, p. 4, definition preceding Remark 8](https://arxiv.org/pdf/1410.5144v2#page=4). -/
public theorem pairing_fire (c : G.Connected) (x y f : I → ℤ) {m : ℤ} (hm : m ≠ 0)
    (eq : ground G *ᵥ f = m • x) :
    pairing G c (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (((y ⬝ᵥ f : ℤ) / (m : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  change raw G x y = _; rw [raw_sym]
  change ((rat y ⬝ᵥ ((qground G)⁻¹ *ᵥ rat x) : ℚ) : AddCircle (1 : ℚ)) = _
  have e := congrArg rat eq; rw [cast_firing, rat_smul] at e
  have solve := congrArg (fun v => (qground G)⁻¹ *ᵥ v) e
  rw [mulVec_mulVec, nonsing_inv_mul _ (unitQ G c), one_mulVec, mulVec_smul] at solve
  have val := congrArg (fun v => rat y ⬝ᵥ v) solve; rw [dotProduct_smul, zsmul_eq_mul] at val
  have cast := (Int.castRingHom ℚ).map_dotProduct y f
  change ((y ⬝ᵥ f : ℤ) : ℚ) = rat y ⬝ᵥ rat f at cast
  congr 1; apply (eq_div_iff (Int.cast_ne_zero.mpr hm)).mpr; rw [mul_comm, ← val, ← cast]

omit [DecidableEq I] in
private lemma connected_iff_trees : G.Connected ↔ 0 < numSpanningTrees G := by
  rw [numSpanningTrees_eq_card_trees, Nat.card_pos_iff]; constructor
  · intro c; obtain ⟨T, le, tree⟩ := c.exists_isTree_le; exact ⟨⟨T, le, tree⟩, inferInstance⟩
  · rintro ⟨⟨T, le, tree⟩, _⟩; exact tree.connected.mono le
omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj]
    [Fintype J] [DecidableEq J] [DecidableRel H.Adj] in
/-- **Connectedness at a common vertex.** The one-vertex sum of two connected graphs is connected.

Source: Gaudet et al., [§2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4), for the wedge construction. Connectedness of the one-vertex sum is not stated there
and is proved here. -/
public theorem join_connected (c : G.Connected) (d : H.Connected) : (join G H).Connected := by
  let left : G →g join G H := ⟨Option.map Sum.inl, by
    rintro (_ | i) (_ | k) h <;> first | exact h | exact (G.loopless.irrefl _ h).elim⟩
  let right : H →g join G H := ⟨Option.map Sum.inr, by
    rintro (_ | j) (_ | l) h <;> first | exact h | exact (H.loopless.irrefl _ h).elim⟩
  apply (join G H).connected_iff_exists_forall_reachable.mpr
  refine ⟨none, ?_⟩
  rintro (_ | (i | j))
  · exact Reachable.refl _
  · exact (c none (some i)).map left
  · exact (d none (some j)).map right
private lemma inv_split (c : G.Connected) (d : H.Connected) : (qground (join G H))⁻¹ =
    fromBlocks (qground G)⁻¹ 0 0 (qground H)⁻¹ := by
  have blocks : qground (join G H) = fromBlocks (qground G) 0 0 (qground H) := by
    unfold qground; rw [ground_join]; ext (i | j) (k | l) <;> rfl
  apply inv_eq_right_inv; rw [blocks, fromBlocks_multiply]
  simp [mul_nonsing_inv _ (unitQ G c), mul_nonsing_inv _ (unitQ H d), fromBlocks_one]

/-- **Orthogonal cut-vertex decomposition.** The canonical group isomorphism for two
connected simple graphs identified at their roots preserves the monodromy pairing: the
value modulo one is the sum of the two within-component values, with no mixed term.

Source: Gaudet et al., [§2.3, Proposition 9, p. 4](https://arxiv.org/pdf/1410.5144v2#page=4), specialized to simple graphs. -/
public theorem orthogonal (c : G.Connected) (d : H.Connected)
    (x y : Classes (join G H)) : pairing _ (join_connected G H c d) x y =
      pairing G c (decompose G H x).1 (decompose G H y).1 +
      pairing H d (decompose G H x).2 (decompose G H y).2 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  simp only [Submodule.mkQ_apply, decompose_mk]
  change ((rat x ⬝ᵥ ((qground (join G H))⁻¹ *ᵥ rat y) : ℚ) : AddCircle (1 : ℚ)) = _
  change _ = ((rat (x ∘ Sum.inl) ⬝ᵥ ((qground G)⁻¹ *ᵥ rat (y ∘ Sum.inl)) : ℚ) : AddCircle (1 : ℚ)) +
    ((rat (x ∘ Sum.inr) ⬝ᵥ ((qground H)⁻¹ *ᵥ rat (y ∘ Sum.inr)) : ℚ) : AddCircle (1 : ℚ))
  rw [inv_split G H c d, ← AddCircle.coe_add]; congr 1
  simp [dotProduct, mulVec, Fintype.sum_sum_type, rat]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- **Intrinsic separation at a vertex.** Partition the nonroot vertices of a graph into two
parts. When no edge crosses the partition, the graph equals the one-vertex sum of its two
restrictions (each includes the root). Thus `decompose` and `orthogonal` apply to an existing
separation, without having to construct the original graph as a sum first.

Source: Gaudet et al., [§2.3, Proposition 9, p. 4 and §5.1, p. 13](https://arxiv.org/pdf/1410.5144v2#page=4), for reduction at a cut vertex. -/
public theorem split_at (K : SimpleGraph (Option (I ⊕ J)))
    (cut : ∀ i j, ¬K.Adj (some (.inl i)) (some (.inr j))) :
    join (K.comap (Option.map Sum.inl)) (K.comap (Option.map Sum.inr)) = K := by
  apply SimpleGraph.ext; funext u v; apply propext
  rcases u with _ | (i | j) <;> rcases v with _ | (k | l) <;> try rfl
  · exact ⟨False.elim, K.loopless.irrefl _⟩
  · exact ⟨False.elim, cut _ _⟩
  · exact ⟨False.elim, fun e => cut _ _ e.symm⟩

/-- **Nondegeneracy of the monodromy pairing.** A class on a connected graph is zero
exactly when its pairing with every class is zero in $\mathbb Q/\mathbb Z$. It suffices in
the proof to pair with single-chip configurations.

Source: Gaudet et al., [§2.1, p. 4, paragraph before Remark 8](https://arxiv.org/pdf/1410.5144v2#page=4), which attributes a proof of nondegeneracy to Shokrieh, Theorem 3.4. The proof given here
pairs with single-chip configurations. -/
public theorem separates (c : G.Connected) (x : Classes G) :
    (∀ y, pairing G c y x = 0) ↔ x = 0 := by
  classical
  refine ⟨?_, fun e y => by rw [e, map_zero]⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  let u := (qground G)⁻¹ *ᵥ rat a
  intro van
  have coords (i : I) : ∃ z : ℤ, (z : ℚ) = u i := by
    have h := van (Submodule.Quotient.mk (Pi.single i (1 : ℤ)))
    change ((rat (Pi.single i 1) ⬝ᵥ u : ℚ) : AddCircle (1 : ℚ)) = 0 at h
    have cast : rat (Pi.single i 1) = Pi.single i (1 : ℚ) := by
      funext j; by_cases e : i = j <;> simp [rat, e]
    rw [cast, single_dotProduct, one_mul, AddCircle.coe_eq_zero_iff] at h; simpa using h
  choose z hz using coords
  change (Submodule.Quotient.mk a : Classes G) = 0
  rw [Submodule.Quotient.mk_eq_zero]; refine ⟨z, ?_⟩
  have ue : rat z = u := funext hz
  have eq : rat (ground G *ᵥ z) = rat a := by
    rw [cast_firing, ue]; dsimp [u]; rw [mulVec_mulVec, mul_nonsing_inv _ (unitQ G c), one_mulVec]
  funext i; exact_mod_cast (show ((ground G *ᵥ z) i : ℚ) = (a i : ℚ) from congrFun eq i)

/-- **Integral class comparison by divisibility.** On a connected graph two chip vectors
represent the same class exactly when each entry of the adjugate applied to their difference
is divisible by the reduced determinant. This test does not enumerate legal firing sequences.

Source: Gaudet et al., [§2.1, p. 3](https://arxiv.org/pdf/1410.5144v2#page=3), for integral principal divisors. The divisibility criterion is not stated there and is
proved here, by Cramer's rule. -/
public theorem class_eq_iff (c : G.Connected) (x y : I → ℤ) :
    (Submodule.Quotient.mk x : Classes G) = Submodule.Quotient.mk y ↔
      ∀ i, (ground G).det ∣ ((ground G).adjugate *ᵥ (x - y)) i := by
  classical
  let L := ground G
  have nz : L.det ≠ 0 := by
    rw [show L.det = _ from ground_det G]; exact_mod_cast ((connected_iff_trees G).mp c).ne'
  rw [Submodule.Quotient.eq]; constructor
  · rintro ⟨z, eq⟩ i; refine ⟨z i, ?_⟩; change L *ᵥ z = x - y at eq
    rw [← eq, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  · intro h; choose z hz using h
    have cert : L.adjugate *ᵥ (x - y) = L.det • z := funext hz
    have e := congrArg (fun b => L *ᵥ b) cert
    change L *ᵥ (L.adjugate *ᵥ (x - y)) = L *ᵥ (L.det • z) at e
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at e
    exact ⟨z, funext fun i => mul_left_cancel₀ nz (congrFun e i).symm⟩

/-- **Order of the connected divisor-class group.** The finite cardinality of the grounded
quotient is the number of spanning trees. In particular the orthogonal decomposition records
more than this cardinality.

Source: Gaudet et al., [§2.1, p. 3](https://arxiv.org/pdf/1410.5144v2#page=3), recalling the Jacobian order theorem. -/
public theorem class_count (c : G.Connected) : Nat.card (Classes G) = numSpanningTrees G := by
  let L := ground G
  have nz : L.det ≠ 0 := by
    rw [show L.det = _ from ground_det G]; exact_mod_cast ((connected_iff_trees G).mp c).ne'
  have inj : Function.Injective L.mulVecLin := by
    intro x y eq
    have h := congrArg (fun v => L.adjugate *ᵥ v) eq
    change L.adjugate *ᵥ (L *ᵥ x) = L.adjugate *ᵥ (L *ᵥ y) at h
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
    exact funext fun i => mul_left_cancel₀ nz (congrFun h i)
  have b := Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective L.mulVecLin inj)
  change L.toLin'.det.natAbs = Nat.card (Classes G) at b
  rw [LinearMap.det_toLin', ground_det] at b; exact b.symm

end SimpleGraph.CutVertex
