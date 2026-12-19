/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import MathlibExt.Combinatorics.Graph.CycleContinuousAntichain
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# The principal edge tripartition and the binary bicycle space

Use the graph's incidence matrix restricted to actual edges. Over the binary field the boundary
kernel consists of even subgraphs and the transposed boundary sends a vertex labeling to its
cut. An edge singleton fails to split into a flow and a cut exactly when a bicycle detects it.
-/

namespace SimpleGraph

open Matrix Finset LinearMap
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
  (numSpanningTrees kirchhoff_matrix_tree_lapMatrix)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Binary vertex-edge boundary matrix.** Restrict the incidence matrix of a finite simple
graph to its actual edges and take entries in the two-element field. Multiplication computes
incident-edge parity; transposed multiplication computes the cut of a vertex labeling.

Source: H. Bruhn, S. Kosuch and M. Win Myint, *Bicycles and left-right tours in locally finite
graphs*, [§§1–3, pp. 2–5](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=2),
for the binary edge space and cut/flow interpretation. The incidence formulation is used here. -/
@[expose] public def binaryBoundaryMatrix : Matrix V G.edgeSet (ZMod 2) :=
  (G.incMatrix (ZMod 2)).submatrix _root_.id Subtype.val

private abbrev B := G.binaryBoundaryMatrix
private abbrev cycle := (B G).mulVecLin.ker
private abbrev cuts := LinearMap.range (B G)ᵀ.mulVecLin

/-- **Binary bicycle space of a finite simple graph.** An edge vector is a bicycle if it
has zero boundary and is the cut of a binary vertex labeling. In particular, the zero
vector is a bicycle; a nonzero bicycle need not be a single circuit.

Source: H. Bruhn, S. Kosuch and M. Win Myint, *Bicycles and left-right tours in locally finite
graphs*, [§1, p. 2](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=2),
for the intersection of cut and cycle spaces. -/
@[expose] public def binaryBicycleSpace : Submodule (ZMod 2) (G.edgeSet → ZMod 2) :=
  G.binaryBoundaryMatrix.mulVecLin.ker ⊓ LinearMap.range G.binaryBoundaryMatrixᵀ.mulVecLin

private lemma cut_apply (p : V → ZMod 2) {u v : V} (adj : G.Adj u v) :
    ((B G)ᵀ *ᵥ p) ⟨s(u, v), adj⟩ = p u + p v := by
  classical
  change (∑ i, G.incMatrix (ZMod 2) i s(u, v) * p i) = _
  simp only [incMatrix_apply', mk'_mem_incidenceSet_iff, adj, true_and,
    ite_mul, one_mul, zero_mul]
  have term (i : V) : (if i = u ∨ i = v then p i else 0) =
      (if i = u then p i else 0) + (if i = v then p i else 0) := by
    by_cases a : i = u <;> by_cases b : i = v <;> simp_all
  simp_rw [term]; simp [sum_add_distrib]

private lemma cut_zero (p : V → ZMod 2) : (B G)ᵀ *ᵥ p = 0 ↔
    ∀ u v, G.Reachable u v → p u = p v := by
  constructor
  · intro h u v path; obtain ⟨w⟩ := path
    induction w with
    | nil => rfl
    | @cons u v w adj _ ih =>
      have e := congrFun h ⟨s(u, v), adj⟩
      rw [cut_apply] at e; exact (CharTwo.add_eq_zero.mp e).trans ih
  · intro h; funext ⟨e, he⟩; induction e using Sym2.ind with
    | _ u v =>
      change G.Adj u v at he
      rw [cut_apply G p he]; exact CharTwo.add_eq_zero.mpr (h _ _ he.reachable)

private lemma gram : B G * (B G)ᵀ = G.lapMatrix (ZMod 2) := by
  have eq : B G * (B G)ᵀ = G.incMatrix (ZMod 2) * (G.incMatrix (ZMod 2))ᵀ := by
    ext i j; change (∑ e : G.edgeSet, G.incMatrix (ZMod 2) i e * G.incMatrix (ZMod 2) j e) =
      ∑ e : Sym2 V, G.incMatrix (ZMod 2) i e * G.incMatrix (ZMod 2) j e
    let f (e : Sym2 V) := G.incMatrix (ZMod 2) i e * G.incMatrix (ZMod 2) j e
    change (∑ e : G.edgeSet, f e) = ∑ e, f e
    have cast : (∑ e : G.edgeSet, f e) = ∑ e ∈ G.edgeFinset, f e := by
      exact (Finset.sum_subtype G.edgeFinset (fun _ => G.mem_edgeFinset) f).symm
    rw [cast]; apply sum_subset (subset_univ _); intro e _ miss
    have no := G.incMatrix_of_notMem_incidenceSet (R := ZMod 2) (a := i)
      (show e ∉ G.incidenceSet i from fun h => miss (G.mem_edgeFinset.mpr h.1))
    simp [f, no]
  rw [eq, G.incMatrix_mul_transpose]; ext i j; by_cases h : i = j
  · subst j; simp [lapMatrix, degMatrix]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, h, CharTwo.neg_eq]

private abbrev dotForm (E : Type*) [Fintype E] : LinearMap.BilinForm (ZMod 2) (E → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2)

private lemma double_ortho {E : Type*} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)) :
    (dotForm E).orthogonal ((dotForm E).orthogonal U) = U := by
  classical
  have nd : (dotForm E).Nondegenerate :=
    ⟨fun x hx ↦ dotProduct_eq_zero x hx,
     fun x hx ↦ dotProduct_eq_zero x fun y ↦ (dotProduct_comm x y).trans (hx y)⟩
  refine LinearMap.BilinForm.orthogonal_orthogonal (B := dotForm E) nd ?_ U
  intro x y h; exact (dotProduct_comm y x).trans h

private lemma ortho_cut : (dotForm G.edgeSet).orthogonal (cuts G) = cycle G := by
  ext x; constructor
  · intro h; change (B G) *ᵥ x = 0; funext i
    have z := h ((B G)ᵀ *ᵥ (Pi.single i 1)) ⟨_, rfl⟩
    change ((B G)ᵀ *ᵥ (Pi.single i 1)) ⬝ᵥ x = 0 at z
    rw [dotProduct_comm, dotProduct_transpose_mulVec, single_dotProduct, one_mul] at z; exact z
  · intro h y hy; obtain ⟨a, rfl⟩ := hy
    change ((B G)ᵀ *ᵥ a) ⬝ᵥ x = 0; rw [dotProduct_comm, dotProduct_transpose_mulVec,
      show B G *ᵥ x = 0 from h, dotProduct_zero]

private lemma ortho_sup :
    (dotForm G.edgeSet).orthogonal (cycle G ⊔ cuts G) = G.binaryBicycleSpace := by
  have dc : (dotForm G.edgeSet).orthogonal (cycle G) = cuts G := by
    rw [← ortho_cut, double_ortho]
  change _ = cycle G ⊓ cuts G
  calc _ = (dotForm G.edgeSet).orthogonal (cycle G) ⊓ (dotForm G.edgeSet).orthogonal (cuts G) :=
          Submodule.orthogonalBilin_sup _ _
    _ = _ := by rw [dc, ortho_cut, inf_comm]

-- Solvability criterion for splitting a binary edge vector into a flow and a cut.
private lemma splits (x : G.edgeSet → ZMod 2) :
    (∃ y ∈ cycle G, x - y ∈ cuts G) ↔ ∀ z ∈ G.binaryBicycleSpace, z ⬝ᵥ x = 0 := by
  rw [← show x ∈ cycle G ⊔ cuts G ↔ ∃ y ∈ cycle G, x-y ∈ cuts G from by
    constructor
    · intro hx; obtain ⟨y, hy, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨y, hy, by simpa using hk⟩
    · rintro ⟨y, hy, h⟩; exact Submodule.mem_sup.mpr ⟨y, hy, _, h, by abel⟩]
  change _ ↔ x ∈ (dotForm G.edgeSet).orthogonal G.binaryBicycleSpace
  rw [← ortho_sup, double_ortho]

/-- **Read–Rosenstiehl principal edge tripartition.** Exactly one of the following holds at
an edge of a finite simple graph: a bicycle uses it; its singleton splits as a flow plus a
cut with the flow using it; or it splits with the cut using it. In the last two cases *all*
splittings agree on which part uses the edge.

Source: P. Rosenstiehl and R. C. Read, *On the Principal Edge Tripartition of a Graph* (1978),
as stated in H. Bruhn, S. Kosuch and M. Win Myint, *Bicycles and left-right tours in locally
finite graphs*, [Theorem 1, pp. 2–3](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=2),
with the [finite-space proof on p. 5](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=5). -/
public theorem principal_edge_tripartition (e : G.edgeSet) :
    let b := G.binaryBoundaryMatrix; let u : G.edgeSet → ZMod 2 := Pi.single e 1
    let F (y : G.edgeSet → ZMod 2) := b *ᵥ y = 0 ∧ u-y ∈ LinearMap.range bᵀ.mulVecLin
    ((∃ z ∈ G.binaryBicycleSpace, z e = 1) ∧ ¬∃ y, F y) ∨
      ((∀ z ∈ G.binaryBicycleSpace, z e = 0) ∧ ∃ k : ZMod 2, ∃ y, F y ∧ y e = k ∧
        ∀ y', F y' → y' e = k) := by
  classical
  let u : G.edgeSet → ZMod 2 := Pi.single e 1
  have solve := splits G u
  simp only [u, dotProduct_single_one] at solve
  by_cases blocked : ∃ z ∈ G.binaryBicycleSpace, z e = 1
  · left; refine ⟨blocked, ?_⟩; rintro ⟨y, hy⟩; obtain ⟨z, hz, one⟩ := blocked
    exact zero_ne_one (((solve.mp ⟨y, hy⟩) z hz).symm.trans one)
  · right
    have zero (z) (hz : z ∈ G.binaryBicycleSpace) : z e = 0 := by
      have no : z e ≠ 1 := fun h => blocked ⟨z, hz, h⟩
      exact (by decide : ∀ v : ZMod 2, v ≠ 1 → v = 0) _ no
    obtain ⟨y, hy, hk⟩ := solve.mpr zero
    refine ⟨zero, y e, y, ⟨hy, hk⟩, rfl, ?_⟩
    intro y' other
    have diff : y' - y ∈ G.binaryBicycleSpace := ⟨(cycle G).sub_mem other.1 hy, by
      have := (cuts G).sub_mem hk other.2
      change y' - y ∈ cuts G
      rwa [show Pi.single e 1 - y - (Pi.single e 1 - y') = y' - y from by abel] at this⟩
    exact sub_eq_zero.mp (zero _ diff)


-- A grounded incidence matrix omits one row. Its transpose is injective on
-- connected graphs, and neither the flow nor the cut space changes on grounding.
private abbrev Rest (r : V) := {x : V // x ≠ r}
private abbrev N (r : V) := (B G).submatrix (Subtype.val : Rest r → V) _root_.id
private abbrev reduced (r : V) := (G.lapMatrix (ZMod 2)).submatrix
  (Subtype.val : Rest r → V) (Subtype.val : Rest r → V)

private def extend (r : V) (p : Rest r → ZMod 2) (x : V) := if h : x ≠ r then p ⟨x, h⟩ else 0

private lemma grounded_cut (r : V) (p : Rest r → ZMod 2) :
    (N G r)ᵀ *ᵥ p = (B G)ᵀ *ᵥ extend r p := by
  funext e; change (∑ i : Rest r, (B G) i e * p i) = ∑ i : V, (B G) i e * extend r p i
  rw [Fintype.sum_eq_add_sum_subtype_ne _ r]
  simp only [extend, ne_self_iff_false, ↓reduceDIte, mul_zero, zero_add]
  apply sum_congr rfl; intro i _; simp [i.prop]

private lemma connected_ground_inj (conn : G.Connected) (r : V) :
    Function.Injective (N G r)ᵀ.mulVecLin := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro p zero
  change (N G r)ᵀ *ᵥ p = 0 at zero; rw [grounded_cut, cut_zero] at zero
  funext i; simpa [extend, i.prop] using zero i r (conn i r)

private lemma grounded_range (r : V) : LinearMap.range (N G r)ᵀ.mulVecLin = cuts G := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨extend r p,(grounded_cut G r p).symm⟩
  · rintro ⟨p, rfl⟩
    let q : V → ZMod 2 := fun v => p v - p r
    have ex : extend r (fun i : Rest r => q i) = q := by
      funext i; by_cases h : i = r <;> simp [extend, h, q]
    have const : (B G)ᵀ *ᵥ (fun _ : V => p r) = 0 := (cut_zero ..).mpr (by simp)
    refine ⟨fun i => q i, ?_⟩; change (N G r)ᵀ *ᵥ _ = _; rw [grounded_cut, ex]
    change (B G)ᵀ *ᵥ (p - fun _ => p r) = _; rw [mulVec_sub, const, sub_zero]; rfl

private lemma grounded_zero (r : V) (y : G.edgeSet → ZMod 2) :
    N G r *ᵥ y = 0 ↔ B G *ᵥ y = 0 := by
  constructor
  · intro h; have away (v : Rest r) : (B G *ᵥ y) v = 0 := congrFun h v
    have all : ∑ v, (B G *ᵥ y) v = 0 := by
      change ∑ v, ∑ e, B G v e * y e = 0
      rw [sum_comm]; apply sum_eq_zero; intro e _; rw [← sum_mul]
      have sum : ∑ v, B G v e = 0 :=
        (G.sum_incMatrix_apply_of_mem_edgeSet (R := ZMod 2) e.prop).trans (by decide)
      rw [sum, zero_mul]
    funext v; by_cases eq : v = r
    · subst v; rw [Fintype.sum_eq_add_sum_subtype_ne _ r] at all; simpa [away] using all
    · exact away ⟨v, eq⟩
  · intro h; funext v; exact congrFun h v

private lemma grounded_gram (r : V) : N G r * (N G r)ᵀ = reduced G r := by
  dsimp only [reduced]; rw [← gram]; rfl

/-- **Grounded binary Laplacian kernel as the bicycle space.** In a connected finite simple
graph, ground a vertex $r$ by deleting its Laplacian row and column over the two-element
field. Mapping a kernel vector to the cut of its zero extension at $r$ is a linear
isomorphism onto the binary bicycle space.

Source: G. Coutinho and H. Liu, *No Laplacian Perfect State Transfer in Trees*,
[p. 7](https://arxiv.org/pdf/1408.2935#page=7), for the spanning-tree parity criterion,
in the paragraph after Corollary 4.2, which points to Berman (1986). The explicit grounded
linear isomorphism is proved here. -/
public noncomputable def bicycleGroundEquiv (conn : G.Connected) (r : V) :
    ((G.lapMatrix (ZMod 2)).submatrix (Subtype.val : {x : V // x ≠ r} → V)
      (Subtype.val : {x : V // x ≠ r} → V)).mulVecLin.ker
      ≃ₗ[ZMod 2] G.binaryBicycleSpace := by
  let cut := (N G r)ᵀ.mulVecLin
  let K := (reduced G r).mulVecLin.ker
  let f : K →ₗ[ZMod 2] G.binaryBicycleSpace := (cut.comp K.subtype).codRestrict _ (by
    intro p; constructor
    · apply (grounded_zero G r _).mp
      change N G r *ᵥ ((N G r)ᵀ *ᵥ p.val) = 0; rw [mulVec_mulVec, grounded_gram]; exact p.prop
    · change cut p.val ∈ cuts G; rw [← grounded_range G r]; exact ⟨_, rfl⟩)
  refine LinearEquiv.ofBijective f ⟨fun p q eq =>
    Subtype.ext (connected_ground_inj G conn r (congrArg Subtype.val eq)), ?_⟩
  intro z; have inCut : z.val ∈ cuts G := z.prop.2
  rw [← grounded_range G r] at inCut; obtain ⟨p, hit⟩ := inCut
  have h : p ∈ K := by
    change reduced G r *ᵥ p = 0; rw [← grounded_gram, ← mulVec_mulVec]
    change N G r *ᵥ (cut p) = 0; rw [show cut p = z.val from hit]
    exact (grounded_zero G r _).mpr z.prop.1
  exact ⟨⟨p, h⟩, Subtype.ext hit⟩

/-- **Edge value of a grounded bicycle.** For a connected finite simple graph, extend a
grounded binary Laplacian null vector by zero at the deleted vertex. The corresponding
bicycle uses precisely the edges on which the two extended endpoint labels differ.

Source: Bruhn, Kosuch and Win Myint, *Bicycles and left-right tours in locally finite graphs*,
[§1, p. 2](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=2),
for cut/flow membership. The explicit grounded evaluation is proved here. -/
public theorem bicycleGroundEquiv_apply_edge (conn : G.Connected) (r u v : V) (adj : G.Adj u v)
    (p : ((G.lapMatrix (ZMod 2)).submatrix (Subtype.val : {i : V // i ≠ r} → V)
      (Subtype.val : {i : V // i ≠ r} → V)).mulVecLin.ker) :
    (G.bicycleGroundEquiv conn r p).val ⟨s(u, v), adj⟩ =
      (if hu : u ≠ r then p.val ⟨u, hu⟩ else 0) + (if hv : v ≠ r then p.val ⟨v, hv⟩ else 0) := by
  change ((N G r)ᵀ *ᵥ p.val) _ = _
  rw [grounded_cut, cut_apply]; rfl

private lemma tree_cast (r : V) : (reduced G r).det = (numSpanningTrees G : ZMod 2) := by
  have h := congrArg (Int.castRingHom (ZMod 2)) (kirchhoff_matrix_tree_lapMatrix G r)
  have mat : (G.lapMatrix ℤ).map (Int.castRingHom (ZMod 2)) = G.lapMatrix (ZMod 2) := by
    ext i j; by_cases eq : i = j <;> simp [lapMatrix, degMatrix, adjMatrix_apply, eq]
  rw [RingHom.map_det_submatrix, mat] at h; simpa using h

/-- **Spanning-tree parity detects bicycles.** A connected finite simple graph has an odd
number of spanning trees if and only if the only binary edge vector which is both a cut and
a flow is the zero vector. The singleton graph has one tree and a zero-dimensional bicycle
space.

Sources:
- G. Coutinho and H. Liu, *No Laplacian Perfect State Transfer in Trees*,
  [p. 7, paragraph after Corollary 4.2](https://arxiv.org/pdf/1408.2935#page=7), state the connected-graph
  parity criterion and point to K. A. Berman.
- K. A. Berman, *Bicycles and Spanning Trees* (1986), [abstract](https://doi.org/10.1137/0607001),
  gives a stronger factorization of the spanning-tree number and a corresponding decomposition
  of bicycle groups. Taking the coefficient group of order two gives the parity criterion. -/
public theorem odd_spanningTrees_iff_bicycleSpace_bot (conn : G.Connected) :
    Odd (numSpanningTrees G) ↔ G.binaryBicycleSpace = ⊥ := by
  obtain ⟨r⟩ := conn.nonempty; let e := G.bicycleGroundEquiv conn r
  rw [← ZMod.natCast_ne_zero_iff_odd, ← tree_cast G r, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (reduced G r).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot]
  exact e.toEquiv.subsingleton_congr


private lemma flow_iff (x : G.edgeSet → ZMod 2) : x ∈ cycle G ↔
    ∀ v : V, Even (univ.filter (fun e : G.edgeSet => v ∈ e.val ∧ x e = 1)).card := by
  classical
  change (B G *ᵥ x = 0) ↔ _
  rw [funext_iff]; apply forall_congr'; intro v
  change (∑ e : G.edgeSet, B G v e * x e) = 0 ↔ _
  have term (e : G.edgeSet) : B G v e * x e = if v ∈ e.val ∧ x e = 1 then 1 else 0 := by
    change (if e.val ∈ G.incidenceSet v then (1 : ZMod 2) else 0) * x e = _
    have mem : e.val ∈ G.incidenceSet v ↔ v ∈ e.val := ⟨And.right, fun h => ⟨e.prop, h⟩⟩
    have val : x e = 0 ∨ x e = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _
    rcases val with z | z <;> by_cases h : v ∈ e.val <;> simp [mem, h, z]
  simp only [term, sum_boole, ZMod.natCast_eq_zero_iff_even]

open Classical in
/-- **Even cuts as bicycles.** A binary vector on the edges of a finite simple graph belongs
to its bicycle space exactly when (i) each vertex is incident to an even number of selected
edges and (ii) its edge values are sums of the endpoint labels for some binary labeling.
Thus its support is an edge cut induced by a vertex bipartition and has even degree at every
vertex.

Source: Bruhn, Kosuch and Win Myint, *Bicycles and left-right tours in locally finite graphs*,
[§1 and §3, pp. 2, 5](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=2),
for the finite cut/flow intersection. -/
public theorem mem_binaryBicycleSpace_iff (x : G.edgeSet → ZMod 2) : x ∈ G.binaryBicycleSpace ↔
    (∀ v : V, Even (univ.filter (fun e : G.edgeSet => v ∈ e.val ∧ x e = 1)).card) ∧
      ∃ p : V → ZMod 2, ∀ u v (a : G.Adj u v), x ⟨s(u, v), a⟩ = p u + p v := by
  classical
  change x ∈ cycle G ∧ x ∈ cuts G ↔ _; rw [flow_iff]; apply and_congr_right; intro _
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p, fun _ _ adj => cut_apply G p adj⟩
  · rintro ⟨p, h⟩; refine ⟨p,?_⟩; funext ⟨e, he⟩; induction e using Sym2.ind with
    | _ u v => exact (cut_apply G p he).trans (h u v he).symm

open Classical in
/-- **Counting flow–cut splittings.** For a finite simple graph, a prescribed binary
edge vector splits as an even flow plus a cut exactly when it is orthogonal to all bicycles.
If it splits, the number of possible flows is two to the dimension of the bicycle space;
otherwise it is zero. Once the flow is chosen the cut is determined.

Source: Bruhn, Kosuch and Win Myint, *Bicycles and left-right tours in locally finite graphs*,
[§3, finite proof on p. 5](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=5),
for the orthogonal-space calculation. The count of splittings for general inputs follows here. -/
public theorem card_flow_cut_splittings (x : G.edgeSet → ZMod 2) :
    Nat.card {y : G.edgeSet → ZMod 2 // G.binaryBoundaryMatrix *ᵥ y = 0 ∧
      x-y ∈ LinearMap.range G.binaryBoundaryMatrixᵀ.mulVecLin} =
    if ∀ z ∈ G.binaryBicycleSpace, z ⬝ᵥ x = 0 then 2 ^ Module.finrank (ZMod 2) G.binaryBicycleSpace
    else 0 := by
  classical
  let choices := {y : G.edgeSet → ZMod 2 // y ∈ cycle G ∧ x-y ∈ cuts G}
  by_cases possible : ∀ z ∈ G.binaryBicycleSpace, z ⬝ᵥ x = 0
  · rw [ite_eq_left possible]; obtain ⟨a, ha, hc⟩ := (splits G x).mpr possible
    let eq : G.binaryBicycleSpace ≃ choices := {
      toFun := fun z => ⟨a+z.val,(cycle G).add_mem ha z.prop.1, by
        rw [← sub_sub]; exact (cuts G).sub_mem hc z.prop.2⟩
      invFun := fun y => ⟨y.val-a,(cycle G).sub_mem y.prop.1 ha, by
        change y.val-a ∈ cuts G
        rw [show y.val-a = (x-a)-(x-y.val) from by abel]; exact (cuts G).sub_mem hc y.prop.2⟩
      left_inv := fun _ => Subtype.ext (by dsimp; abel)
      right_inv := fun _ => Subtype.ext (by dsimp; abel) }
    change Nat.card choices = _
    rw [← Nat.card_congr eq, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  · rw [ite_eq_right possible]; have empty : IsEmpty choices := ⟨fun y =>
      possible ((splits G x).mp ⟨y.val, y.prop⟩)⟩
    exact @Nat.card_of_isEmpty choices empty

/-- **Reciprocity of principal flows.** If singleton edges $e, f$ in a finite simple graph
admit flow–cut splittings, the flow for $e$ uses $f$ exactly when the flow for $f$ uses $e$.
This holds for every pair of choices, even if the graph has nonzero bicycles.

Source: Bruhn, Kosuch and Win Myint, *Bicycles and left-right tours in locally finite graphs*,
[§4, Lemma 12(i), pp. 8–9](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=8), attribute the finite
result to Rosenstiehl and Read (1978). Their lemma is stated for trivial bicycle space; just
before it they note that the result also holds without that restriction. Here the equality is
proved for any choices of splittings of the two singletons. -/
public theorem principal_flow_reciprocity (e f : G.edgeSet) (y z : G.edgeSet → ZMod 2)
    (hy : G.binaryBoundaryMatrix *ᵥ y = 0) (hz : G.binaryBoundaryMatrix *ᵥ z = 0)
    (ke : Pi.single e 1 - y ∈ LinearMap.range G.binaryBoundaryMatrixᵀ.mulVecLin)
    (kf : Pi.single f 1 - z ∈ LinearMap.range G.binaryBoundaryMatrixᵀ.mulVecLin) : y f = z e := by
  have ortho (a b : G.edgeSet → ZMod 2) (ha : a ∈ cycle G) (hb : b ∈ cuts G) : b ⬝ᵥ a = 0 :=
    (show a ∈ (dotForm G.edgeSet).orthogonal (cuts G) from (ortho_cut G).symm ▸ ha) b hb
  have h₁ := ortho z _ hz ke; have h₂ := ortho y _ hy kf
  rw [sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero] at h₁ h₂
  exact h₂.trans ((dotProduct_comm z y).trans h₁.symm)

/-- **Parity of spanning trees gives a binary cut projection.** In a connected finite
simple graph with an odd number of spanning trees, ground any vertex, write $N$ for the
remaining binary incidence rows, and put $P=N^{\mathsf T}(NN^{\mathsf T})^{-1}N$.
For every input $x$, $Px$ is the unique cut for which $x-Px$ is a flow. Thus the resulting
cut is independent of the vertex used for grounding.

Source: G. Coutinho and H. Liu, *No Laplacian Perfect State Transfer in Trees*,
[p. 7, after Corollary 4.2](https://arxiv.org/pdf/1408.2935#page=7), for the spanning-tree
parity criterion. This projection formula in characteristic two is derived here. -/
public theorem binary_cut_projection (conn : G.Connected) (odd : Odd (numSpanningTrees G)) (r : V)
    (x : G.edgeSet → ZMod 2) :
    let b := G.binaryBoundaryMatrix
    let n := b.submatrix (Subtype.val : {i : V // i ≠ r} → V) _root_.id
    let p := nᵀ * (n*nᵀ)⁻¹ * n
    p *ᵥ x ∈ LinearMap.range bᵀ.mulVecLin ∧ b *ᵥ (x - p *ᵥ x) = 0 ∧
      ∀ y ∈ LinearMap.range bᵀ.mulVecLin, b *ᵥ (x-y) = 0 → y = p *ᵥ x := by
  let n := N G r; let a := reduced G r; let y := nᵀ *ᵥ (a⁻¹ *ᵥ (n *ᵥ x))
  have gram : n * nᵀ = a := grounded_gram G r
  have unit : IsUnit a.det := isUnit_iff_ne_zero.mpr (by
    rw [show a.det = _ from tree_cast G r]; exact ZMod.natCast_ne_zero_iff_odd.mpr odd)
  have cut : y ∈ cuts G := by rw [← grounded_range G r]; exact ⟨_, rfl⟩
  have flow : x-y ∈ cycle G := (grounded_zero G r _).mp (by
    rw [mulVec_sub]; change n *ᵥ x - n *ᵥ (nᵀ *ᵥ (a⁻¹ *ᵥ (n *ᵥ x))) = 0
    rw [mulVec_mulVec, gram, mulVec_mulVec, a.mul_nonsing_inv unit, one_mulVec, sub_self])
  dsimp only; change _ ∧ _ ∧ _
  have eq : (nᵀ * (n*nᵀ)⁻¹ * n) *ᵥ x = y := by rw [gram, ← mulVec_mulVec, ← mulVec_mulVec]
  change _ ∈ cuts G ∧ _ ∈ cycle G ∧ ∀ z ∈ cuts G, _ ∈ cycle G → z = _
  rw [show ((B G).submatrix Subtype.val _root_.id) = n from rfl, eq]
  refine ⟨cut, flow, fun z hz hf => sub_eq_zero.mp ?_⟩
  have h : z-y ∈ G.binaryBicycleSpace := ⟨by
    rw [show z-y = (x-y)-(x-z) from by abel]
    exact (cycle G).sub_mem flow hf, (cuts G).sub_mem hz cut⟩
  have trivial := (odd_spanningTrees_iff_bicycleSpace_bot G conn).mp odd
  exact (G.binaryBicycleSpace.eq_bot_iff.mp trivial) _ h


private lemma del_gram (r : V) (e : G.edgeSet) :
    reduced (G.deleteEdges {e.val}) r =
      reduced G r - vecMulVec ((N G r).col e) ((N G r).col e) := by
  classical
  let H := G.deleteEdges {e.val}
  have eq (i : V) (t : Sym2 V) : H.incMatrix (ZMod 2) i t =
      if t = e.val then 0 else G.incMatrix (ZMod 2) i t := by
    have edges : t ∈ H.edgeSet ↔ t ∈ G.edgeSet ∧ t ≠ e.val := by simp [H, edgeSet_deleteEdges]
    change (if t ∈ H.edgeSet ∧ i ∈ t then 1 else 0) =
      if t = e.val then 0 else if t ∈ G.edgeSet ∧ i ∈ t then 1 else 0
    simp only [edges]; by_cases h : t = e.val <;> simp [h]
  ext i j
  have g (K : SimpleGraph V) [DecidableRel K.Adj] : K.lapMatrix (ZMod 2) =
      K.incMatrix (ZMod 2) * (K.incMatrix (ZMod 2))ᵀ := by
    rw [incMatrix_mul_transpose]; ext v w; by_cases h : v = w <;> simp [lapMatrix, degMatrix,
      adjMatrix_apply, h, CharTwo.neg_eq]
  change H.lapMatrix (ZMod 2) i j = G.lapMatrix (ZMod 2) i j -
    G.incMatrix (ZMod 2) i e.val * G.incMatrix (ZMod 2) j e.val
  rw [g H, g G, Matrix.mul_apply, Matrix.mul_apply]
  let f (t : Sym2 V) := G.incMatrix (ZMod 2) i t * G.incMatrix (ZMod 2) j t
  have term (t) : H.incMatrix (ZMod 2) i t * H.incMatrix (ZMod 2) j t =
      if t = e.val then 0 else f t := by
    rw [eq, eq]; by_cases h : t = e.val <;> simp [h, f]
  simp only [transpose_apply, term]; change _ = (∑ t, f t) - f e.val
  rw [← sum_erase_add _ f (mem_univ e.val), add_sub_cancel_right,
    ← sum_erase_add _ _ (mem_univ e.val)]
  simp only [↓reduceIte, add_zero]; apply sum_congr rfl; intro t ht; simp [(mem_erase.mp ht).1]

/-- **Odd spanning trees after deleting an edge of a graph with odd tree count.** In a
finite simple graph with an odd number of spanning trees, ground any vertex and
project the edge singleton onto the binary cut space along the flow space. Deleting that
edge leaves an odd number of spanning trees exactly when the cut projection is zero on the
edge itself. A bridge is included: its deletion gives zero trees.

Source: Bruhn, Kosuch and Win Myint, *Bicycles and left-right tours in locally finite graphs*,
[§4, pp. 8–9](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=9),
for principal cuts. This deletion test is derived here from the matrix-tree theorem and a
rank-one update over the binary field. -/
public theorem odd_spanningTrees_delete_iff_projection (odd : Odd (numSpanningTrees G)) (r : V)
    (e : G.edgeSet) :
    let n := G.binaryBoundaryMatrix.submatrix (Subtype.val : {i : V // i ≠ r} → V) _root_.id
    Odd (numSpanningTrees (G.deleteEdges {e.val})) ↔ (nᵀ * (n*nᵀ)⁻¹ * n) e e = 0 := by
  classical
  let a := reduced G r; let n := N G r; let v := n.col e
  have unit : IsUnit a.det := isUnit_iff_ne_zero.mpr (by
    rw [show a.det = _ from tree_cast G r]; exact ZMod.natCast_ne_zero_iff_odd.mpr odd)
  have aone : a.det = 1 := (tree_cast ..).trans (ZMod.natCast_eq_one_iff_odd.mpr odd)
  have update : reduced (G.deleteEdges {e.val}) r =
      a + replicateCol Unit v * replicateRow Unit v := by
    rw [del_gram, sub_eq_add_neg, ZModModule.neg_eq_self]; congr 1; ext i j
    simp [Matrix.mul_apply, vecMulVec, v, n]
  rw [← ZMod.natCast_eq_one_iff_odd, ← tree_cast _ r, update,
    det_add_replicateCol_mul_replicateRow unit, aone, one_mul, det_unique]
  change 1 + ((replicateRow Unit v * a⁻¹) * replicateCol Unit v) () () = 1 ↔ _
  have entry : ((replicateRow Unit v * a⁻¹) * replicateCol Unit v) () () = (nᵀ * a⁻¹ * n) e e := by
    simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, transpose_apply]; rfl
  rw [entry]; change _ ↔ (nᵀ * (n*nᵀ)⁻¹ * n) e e = 0
  rw [show n*nᵀ = a from grounded_gram G r]; simp

open MathlibExt.GraphTheory.CycleContinuousAntichainWanted in
/-- **Incidence flow as a finite multigraph cycle.** On a finite simple graph, an edge
vector has zero binary boundary exactly when its support belongs to the binary cycle space
of the endpoint-pair multigraph with the same edges. The chosen ordering of the two ends
does not affect membership.

Source: Bruhn, Kosuch and Win Myint, *Bicycles and left-right tours in locally finite graphs*,
[§§2–3, pp. 4–5](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm2008292.pdf#page=5),
for binary cycle space; this representation equivalence is proved here. -/
public theorem binaryBoundary_support_cycleSpace {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (x : H.edgeSet → ZMod 2) :
    let M : FGraph := ⟨U, H.edgeSet, fun e => e.val.out⟩
    H.binaryBoundaryMatrix *ᵥ x = 0 ↔ {e | x e = 1} ∈ cycleSpace M := by
  classical
  change x ∈ cycle H ↔ _; rw [flow_iff]
  change _ ↔ Set.Finite _ ∧ ∀ v : U, Even (Set.ncard {e : H.edgeSet | x e = 1 ∧
    ((e.val.out.1 = v ∧ e.val.out.2 ≠ v) ∨ (e.val.out.1 ≠ v ∧ e.val.out.2 = v))})
  rw [and_iff_right (Set.toFinite _)]; apply forall_congr'; intro v
  rw [← Set.ncard_coe_finset]; apply iff_of_eq; apply congrArg Even; apply congrArg Set.ncard; ext e
  have pair : s(e.val.out.1, e.val.out.2) = e.val := Sym2.mk_fst_out_snd_out _
  have ne : e.val.out.1 ≠ e.val.out.2 := by
    apply SimpleGraph.Adj.ne (G := H)
    change s(e.val.out.1, e.val.out.2) ∈ H.edgeSet; rw [pair]; exact e.prop
  simp only [mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  have mem : v ∈ e.val ↔ v = e.val.out.1 ∨ v = e.val.out.2 := by
    conv_lhs => rw [← pair]
    exact Sym2.mem_iff
  rw [mem]; grind

/-- **Counting bicycles by grounded binary potentials.** In a connected finite simple graph,
the number of bicycles is the number of vertex potentials on the ungrounded vertices killed
by the reduced binary Laplacian. This count is independent of which vertex was grounded.

Source: Coutinho and Liu, *No Laplacian Perfect State Transfer in Trees*,
[p. 7](https://arxiv.org/pdf/1408.2935#page=7), for the parity criterion. The full count of
grounded solutions follows from the linear isomorphism proved here. -/
public theorem card_binaryBicycleSpace (conn : G.Connected) (r : V) :
    let m := (G.lapMatrix (ZMod 2)).submatrix (Subtype.val : {x : V // x ≠ r} → V)
      (Subtype.val : {x : V // x ≠ r} → V)
    Nat.card G.binaryBicycleSpace = (univ.filter (fun x => m *ᵥ x = 0)).card := by
  classical
  rw [← Nat.card_congr (G.bicycleGroundEquiv conn r).toEquiv, Nat.card_eq_fintype_card]
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using
    Fintype.card_subtype (fun x => x ∈ (reduced G r).mulVecLin.ker)

end SimpleGraph
