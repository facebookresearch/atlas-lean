/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CutRank
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Edge pivots, principal nullities and the interlace polynomial

The pivot used here is the three-local-complement pivot: labels stay on the same vertices,
but the neighborhoods of the two endpoints are interchanged off the pivot edge. This differs
by endpoint transposition from the pivot convention of Arratia, Bollobás and Sorkin.
-/

namespace SimpleGraph
namespace Interlace

open Matrix Finset Module
open scoped Matrix symmDiff
variable {V : Type*} (G : SimpleGraph V)
private abbrev K := ZMod 2
private noncomputable def A : Matrix V V K := by classical exact G.adjMatrix K

/-- **Edge pivot by three local complementations.** Pivot on an edge $ab$ by complementing
locally at $a$, then $b$, then $a$. The operations are defined for every vertex pair;
the principal-nullity and reduction theorems require that $a$ and $b$ be adjacent.

Sources:
- S. Oum, *Rank-width and vertex-minors*,
  [Definition 2.2 and Proposition 2.3, pp. 3–4](https://mathsci.kaist.ac.kr/~sangil/pdf/vminor1.pdf#page=3),
  for the three local complementations and the exchange of the endpoint neighborhoods.
- Arratia, Bollobás and Sorkin,
  [*A two-variable interlace polynomial*, Definition 1 and (4), p. 3](https://arxiv.org/pdf/math/0209054v3#page=3),
  leave the endpoints in place without exchanging their neighborhoods. Transposing the endpoints
  converts between the two conventions. -/
@[expose] public def edgePivot (a b : V) : SimpleGraph V :=
  ((G.localComplement a).localComplement b).localComplement a

private lemma apply_A (x y : V) [Decidable (G.Adj x y)] : A G x y = if G.Adj x y then 1 else 0 := by
  classical
  by_cases h : G.Adj x y <;> simp [A, adjMatrix_apply, h]
private lemma sym (x y : V) : A G x y = A G y x := by
  classical exact (G.isSymm_adjMatrix (α := K)).apply y x
private lemma diag (x : V) : A G x x = 0 := by
  classical exact congrFun (G.diag_adjMatrix K) x
private lemma atEdge {x y : V} (h : G.Adj x y) : A G x y = 1 := by classical simp [apply_A, h]
private lemma lc_self (a i : V) : A (G.localComplement a) a i = A G a i := by
  classical simp only [apply_A, localComplement_adj_left]
private lemma lc_entry {i j : V} (ij : i ≠ j) (v : V) : A (G.localComplement v) i j =
    A G i j + A G v i * A G v j := by
  classical
  by_cases h : G.Adj i j <;> by_cases l : G.Adj v i <;> by_cases r : G.Adj v j <;>
    simp [apply_A, localComplement_adj, ij, h, l, r]; rfl

private abbrev unitAt [DecidableEq V] (a : V) : V → K := Pi.single a 1
private noncomputable def col [DecidableEq V] (a i : V) : K := A G a i + unitAt a i

private lemma pivot_entry [DecidableEq V] {a b : V} (h : G.Adj a b) (i j : V) :
    A (edgePivot G a b) i j = A G i j + col G a i * col G b j + col G b i * col G a j := by
  classical
  let B := G.localComplement a
  let C := B.localComplement b
  have ab := h.ne
  have ba : b ≠ a := ab.symm
  have eba : A B b a = 1 := by rw [sym B, lc_self, atEdge G h]
  have bx (x : V) (hx : x ≠ b) : A B b x = A G b x + A G a x := by
    rw [lc_entry G hx.symm, atEdge G h, one_mul]
  have ax (x : V) (ha : x ≠ a) (hb : x ≠ b) : A C a x = A G b x := by
    rw [lc_entry B ha.symm, eba, one_mul, bx x hb, lc_self]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have endpoint (x : V) (ha : x ≠ a) (hb : x ≠ b) : A (edgePivot G a b) a x = A G b x :=
    (lc_self C a x).trans (ax x ha hb)
  have endpoint' (x : V) (ha : x ≠ a) (hb : x ≠ b) : A (edgePivot G a b) b x = A G a x := by
    rw [edgePivot, lc_entry C hb.symm, ax x ha hb, show A C a b = 1 by rw [sym C, lc_self, eba],
      lc_self B, bx x hb, one_mul, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have ab' : A (edgePivot G a b) a b = 1 := by rw [edgePivot, lc_self, sym C, lc_self, eba]
  have symR (i j : V) : A G i j + col G a i * col G b j + col G b i * col G a j =
      A G j i + col G a j * col G b i + col G b j * col G a i := by rw [sym G i j]; ring
  have rowa (j : V) :
      A (edgePivot G a b) a j = A G a j + col G a a * col G b j + col G b a * col G a j := by
    by_cases ja : j = a
    · subst j; simp [col, unitAt, diag, atEdge G h.symm, ab, CharTwo.add_self_eq_zero]
    by_cases jb : j = b
    · subst j
      simp [col, unitAt, diag, atEdge G h, atEdge G h.symm, ab', ba, ab, CharTwo.add_self_eq_zero]
    rw [endpoint j ja jb]
    simp [col, unitAt, diag, atEdge G h.symm, ja, jb, ab,
      add_right_comm, CharTwo.add_self_eq_zero]
  have rowb (j : V) (ja : j ≠ a) :
      A (edgePivot G a b) b j = A G b j + col G a b * col G b j + col G b b * col G a j := by
    by_cases jb : j = b
    · subst j; simp [col, unitAt, diag, atEdge G h, ba, CharTwo.add_self_eq_zero]
    rw [endpoint' j ja jb]
    simp [col, unitAt, diag, atEdge G h, ja, jb, ba, CharTwo.add_self_eq_zero]
  by_cases ia : i = a
  · subst i; exact rowa j
  by_cases ja : j = a
  · subst j; rw [sym _ i a, symR]; exact rowa i
  by_cases ib : i = b
  · subst i; exact rowb j ja
  by_cases jb : j = b
  · subst j; rw [sym _ i b, symR]; exact rowb i ia
  by_cases ij : i = j
  · subst j; simp [diag, mul_comm, CharTwo.add_self_eq_zero]
  rw [edgePivot, lc_entry C ij, lc_entry B ij, lc_entry G ij, ax i ia ib, ax j ja jb,
    bx i ib, bx j jb]
  simp only [col, unitAt, Pi.single_apply, ite_eq_right ia, ite_eq_right ja, ite_eq_right ib,
    ite_eq_right jb, add_zero]
  ring_nf; simp [show (2 : K) = 0 from rfl]

section Ambient

variable [Fintype V]

private lemma dot_col [DecidableEq V] (a : V) (x : V → K) :
    col G a ⬝ᵥ x = (A G *ᵥ x) a + x a := by
  change (A G a + Pi.single a 1) ⬝ᵥ x = _
  rw [add_dotProduct, single_one_dotProduct]; rfl

private lemma pivot_dot [DecidableEq V] {a b : V} (h : G.Adj a b) (x : V → K) (i : V) :
    (A (edgePivot G a b) *ᵥ x) i = (A G *ᵥ x) i + col G a i * ((A G *ᵥ x) b + x b) +
      col G b i * ((A G *ᵥ x) a + x a) := by
  change (∑ j, A (edgePivot G a b) i j * x j) = _
  simp_rw [pivot_entry G h, add_mul, mul_assoc]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [← dot_col G b, ← dot_col G a]; rfl

private lemma unit_dot [DecidableEq V] (M : Matrix V V K) (i a : V) :
    (M *ᵥ unitAt a) i = M i a := by
  exact congrFun (M.mulVec_single_one a) i

-- Brijder–Hoogeboom (2): at the pivot endpoints the old output becomes the new input.
private lemma transfer [DecidableEq V] {a b : V} (h : G.Adj a b) (x : V → K) :
    let y := A G *ᵥ x
    let x' := fun i => if i = a ∨ i = b then y i else x i
    A (edgePivot G a b) *ᵥ x' = fun i => if i = a ∨ i = b then x i else y i := by
  intro y x'
  let s := y a + x a; let t := y b + x b; let B := A (edgePivot G a b)
  have input : x' = x + s • unitAt a + t • unitAt b := by
    funext i; by_cases ia : i = a <;> by_cases ib : i = b <;>
      simp_all [x', s, t, unitAt, add_left_comm] <;> ring_nf <;> simp [show (2 : K) = 0 from rfl]
  have ca (i : V) : B i a = A G b i + unitAt a i + unitAt b i := by
    rw [show B i a = _ from pivot_entry G h i a, sym G i a]
    simp [col, unitAt, Pi.single_apply, atEdge G h.symm, diag, h.ne, add_comm, add_left_comm,
      CharTwo.add_self_eq_zero]
  have cb (i : V) : B i b = A G a i + unitAt a i + unitAt b i := by
    rw [show B i b = _ from pivot_entry G h i b, sym G i b]
    simp [col, unitAt, Pi.single_apply, atEdge G h, diag, h.ne.symm, add_assoc,
      add_comm, add_left_comm, CharTwo.add_self_eq_zero]
  change B *ᵥ x' = _
  rw [input, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit_dot, ca, cb]
  rw [show (B *ᵥ x) i = y i + col G a i * t + col G b i * s from pivot_dot G h x i]
  have clean : y i + col G a i * t + col G b i * s + s * (A G b i + unitAt a i + unitAt b i) +
      t * (A G a i + unitAt a i + unitAt b i) = y i + s * unitAt a i + t * unitAt b i := by
    unfold col; ring_nf; simp [show (2 : K) = 0 from rfl]
  rw [clean]; by_cases ia : i = a <;> by_cases ib : i = b <;>
    simp_all [unitAt, Pi.single_apply, s, t, add_left_comm] <;>
      ring_nf <;> simp [show (2 : K) = 0 from rfl]

/-- **Binary principal adjacency nullity.** For a vertex subset $S$, this is the dimension
over $\mathbb F_2$ of the kernel of the adjacency matrix restricted to rows and columns
both indexed by $S$. It is a principal-submatrix nullity, not a cut rank.

Source: R. Arratia, B. Bollobás and G. B. Sorkin, [*A two-variable interlace polynomial*, §1, equations (1)–(2), p. 2](https://arxiv.org/pdf/math/0209054v3#page=2). -/
public noncomputable def principalNullity (S : Finset V) : ℕ := by
  classical
  exact Module.finrank (ZMod 2) ((G.adjMatrix (ZMod 2)).submatrix (fun i : S => i.val)
    (fun j : S => j.val)).mulVecLin.ker

-- Ambient equations of a principal kernel: input supported in S, output zero on S.
private def space (M : Matrix V V K) (S : Finset V) : Submodule K (V → K) where
  carrier := {x | (∀ i ∉ S, x i = 0) ∧ ∀ i ∈ S, (M *ᵥ x) i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x z ⟨hx, hy⟩ ⟨hz, hw⟩
    exact ⟨fun i hi => by simp [hx i hi, hz i hi],
      fun i hi => by simp [Matrix.mulVec_add, hy i hi, hw i hi]⟩
  smul_mem' := by
    rintro c x ⟨hx, hy⟩
    exact ⟨fun i hi => by simp [hx i hi], fun i hi => by simp [Matrix.mulVec_smul, hy i hi]⟩

private lemma dim_space (S : Finset V) : finrank K (space (A G) S) = principalNullity G S := by
  classical
  let M := A G; let N := M.submatrix (fun i : S => i.val) (fun j : S => j.val)
  have eq (x : V → K) (off : ∀ i ∉ S, x i = 0) (i : S) :
      (N *ᵥ fun j : S => x j.val) i = (M *ᵥ x) i.val := by
    change (∑ j : S, M i.val j.val * x j.val) = ∑ j, M i.val j * x j
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun j => M i.val j * x j)]
    exact sum_subset (subset_univ _) (fun j _ hj => by simp [off j hj])
  let f : space M S →ₗ[K] N.mulVecLin.ker := {
    toFun x := ⟨fun i => x.val i.val, by
      apply LinearMap.mem_ker.mpr; funext i
      exact (eq x.val x.prop.1 i).trans (x.prop.2 i.val i.prop)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply (LinearEquiv.ofBijective f ?_).finrank_eq
  constructor
  · intro x z h; apply Subtype.ext; funext i; by_cases hi : i ∈ S
    · exact congrArg (fun q : N.mulVecLin.ker => q.val ⟨i, hi⟩) h
    · rw [x.prop.1 i hi, z.prop.1 i hi]
  · intro z; let x (i : V) := if h : i ∈ S then z.val ⟨i, h⟩ else 0
    have off i (hi : i ∉ S) : x i = 0 := dite_eq_right hi
    have restr : (fun i : S => x i.val) = z.val := funext fun i => dite_eq_left i.prop
    refine ⟨⟨x, off, fun i hi => ?_⟩, Subtype.ext restr⟩
    rw [← eq x off ⟨i, hi⟩, restr]; exact congrFun (LinearMap.mem_ker.mp z.prop) ⟨i, hi⟩

omit [Fintype V] in
private lemma pivot_invol (a b : V) : edgePivot (edgePivot G a b) a b = G := by
  simp [edgePivot, localComplement_localComplement]

private noncomputable def changeInput [DecidableEq V] (a b : V) : (V → K) →ₗ[K] (V → K) where
  toFun x i := if i = a ∨ i = b then (A G *ᵥ x) i else x i
  map_add' x z := by funext i; by_cases hi : i = a ∨ i = b <;> simp [hi, Matrix.mulVec_add]
  map_smul' c x := by funext i; by_cases hi : i = a ∨ i = b <;> simp [hi, Matrix.mulVec_smul]

private lemma switched [DecidableEq V] {a b : V} (h : G.Adj a b) (S : Finset V)
    (x : space (A G) S) :
    changeInput G a b x.val ∈ space (A (edgePivot G a b)) (S ∆ {a, b}) := by
  have y := transfer G h x.val
  change A (edgePivot G a b) *ᵥ (changeInput G a b x.val) = _ at y
  constructor
  · intro i hi; change (if i = a ∨ i = b then _ else _) = _; split_ifs with inside
    · exact x.prop.2 i (by simpa [mem_symmDiff, inside] using hi)
    · exact x.prop.1 i (by simpa [mem_symmDiff, inside] using hi)
  · intro i hi; rw [y]; dsimp only; split_ifs with inside
    · exact x.prop.1 i (by simpa [mem_symmDiff, inside] using hi)
    · exact x.prop.2 i (by simpa [mem_symmDiff, inside] using hi)

end Ambient

private lemma null_pivot_finite [Finite V] [DecidableEq V] {a b : V} (h : G.Adj a b)
    (S : Finset V) :
    principalNullity (edgePivot G a b) (S ∆ {a, b}) = principalNullity G S := by
  classical
  let := Fintype.ofFinite V
  let B := edgePivot G a b; let T := S ∆ {a, b}
  have bh : B.Adj a b := by
    change (((G.localComplement a).localComplement b).localComplement a).Adj a b
    rw [localComplement_adj_left, adj_comm _ a b, localComplement_adj_left, adj_comm _ b a,
      localComplement_adj_left]; exact h
  let f : space (A G) S →ₗ[K] space (A B) T :=
    ((changeInput G a b).domRestrict _).codRestrict _ (switched G h S)
  have undo (x : V → K) : changeInput B a b (changeInput G a b x) = x := by
    funext i; change (if i = a ∨ i = b then (A B *ᵥ changeInput G a b x) i else _) = _
    rw [show A B *ᵥ changeInput G a b x = _ from transfer G h x]
    by_cases hi : i = a ∨ i = b <;> simp [changeInput, hi]
  rw [← dim_space, ← dim_space]; symm
  apply (LinearEquiv.ofBijective f ?_).finrank_eq
  constructor
  · intro x z he; apply Subtype.ext; rw [← undo x.val, ← undo z.val]
    exact congrArg _ (congrArg Subtype.val he)
  · intro z; let x := changeInput B a b z.val
    have sx := switched B bh T z
    have back : T ∆ {a, b} = S := by simp [T]
    rw [back, pivot_invol] at sx
    have right : changeInput G a b x = z.val := by
      have out := transfer B bh z.val
      rw [pivot_invol] at out; funext i; change (if i = a ∨ i = b then (A G *ᵥ x) i else x i) = _
      rw [show A G *ᵥ x = _ from out]; by_cases hi : i = a ∨ i = b <;> simp [x, changeInput, hi]
    exact ⟨⟨x, sx⟩, Subtype.ext right⟩

private noncomputable def block (S : Finset V) :=
  (A G).submatrix (fun i : S => i.val) (fun j : S => j.val)

private lemma rank_null (S : Finset V) : (block G S).rank + principalNullity G S = S.card := by
  classical
  have eq := (block G S).mulVecLin.finrank_range_add_finrank_ker
  unfold principalNullity block A Matrix.rank at *
  simpa only [finrank_pi, Fintype.card_coe] using eq

private lemma null_map {W : Type*} (H : SimpleGraph W) (e : H ↪g G) (S : Finset W) :
    principalNullity G (S.map e.toEmbedding) = principalNullity H S := by
  classical
  let f := Finset.equivMap e.toEmbedding S
  have mat : block H S = (block G (S.map e.toEmbedding)).submatrix f f := by
    ext i j; change A H i.val j.val = A G (e i.val) (e j.val)
    simp only [apply_A, e.map_adj_iff]
  have h := rank_null H S; have k := rank_null G (S.map e.toEmbedding)
  rw [mat, Matrix.rank_submatrix] at h; rw [card_map] at k; omega

private def lcEmb {W : Type*} {H : SimpleGraph W} (e : H ↪g G) (a : W) :
    H.localComplement a ↪g G.localComplement (e a) where
  toEmbedding := e.toEmbedding
  map_rel_iff' := by intro i j; change (G.localComplement (e a)).Adj (e i) (e j) ↔ _
                     simp only [localComplement_adj, e.map_adj_iff, e.injective.ne_iff]

/-- **Principal nullity is transported by edge pivot and symmetric difference.** Pivoting on
an edge $ab$ and toggling membership of both endpoints in $S$ leaves the binary adjacency
nullity unchanged. The statement is for every finite vertex subset, even in an infinite
graph, and not just for the distribution of nullities of subsets of the whole graph.

Sources:
- R. Brijder and H. J. Hoogeboom, [equation (2), p. 5](https://arxiv.org/pdf/0912.0878v3#page=5)
  and [Theorem 5, p. 6](https://arxiv.org/pdf/0912.0878v3#page=6), give the input/output
  exchange and its exact principal-nullity identity for finite matrices. Here the edge case on a
  finite subset of a possibly infinite graph follows by restricting to that subset and the two
  endpoints.
- M. J. Tsatsomeros, [Theorem 3.1, p. 4](https://arxiv.org/pdf/math/9807132v1#page=4),
  characterizes the principal pivot transform over the complex numbers by exchanging the
  selected input and output coordinates; Brijder and Hoogeboom use the field version. -/
public theorem principalNullity_edgePivot [DecidableEq V] {a b : V} (h : G.Adj a b) (S : Finset V) :
    principalNullity (edgePivot G a b) (S ∆ {a, b}) = principalNullity G S := by
  classical
  let U := insert a (insert b S)
  let H := G.induce (U : Set V)
  let e : H ↪g G := Embedding.induce _
  let u : U := ⟨a, by simp [U]⟩; let v : U := ⟨b, by simp [U]⟩
  let T := U.attach.filter fun i => i.val ∈ S
  have sub : S ⊆ U := by intro i hi; simp [U, hi]
  have im : T.map e.toEmbedding = S := by
    ext j; change (j ∈ T.map (Function.Embedding.subtype _)) ↔ _; rw [mem_map]; constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hj; exact ⟨⟨j, sub hj⟩, mem_filter.mpr ⟨mem_attach .., hj⟩, rfl⟩
  let g : edgePivot H u v ↪g edgePivot G a b := lcEmb _ (lcEmb _ (lcEmb G e u) v) u
  have im' : (T ∆ {u, v}).map g.toEmbedding = S ∆ {a, b} := by
    change (T ∆ {u, v}).map e.toEmbedding = _
    rw [map_eq_image, image_symmDiff _ _ e.toEmbedding.injective, ← map_eq_image, im]
    simp [u, v, e]; rfl
  have key := null_pivot_finite H (a := u) (b := v) (show H.Adj u v from h) T
  rw [← im', ← im]; exact (null_map _ _ g _).trans (key.trans (null_map G H e T).symm)

/-- **Rank and nullity of an induced adjacency block.** The binary rank of the adjacency
block indexed by $S$, plus its principal nullity, equals $|S|$.

Source: Arratia, Bollobás and Sorkin, [§1, p. 2](https://arxiv.org/pdf/math/0209054v3#page=2),
for the rank and nullity in the two-variable interlace polynomial. -/
public theorem principal_rank_add_nullity (S : Finset V) [DecidableRel G.Adj] :
    ((G.adjMatrix (ZMod 2)).submatrix (fun i : S => i.val) (fun j : S => j.val)).rank +
      principalNullity G S = S.card := by
  have e : A G = G.adjMatrix K := by ext i j; simp [apply_A, adjMatrix_apply]
  have h := rank_null G S; unfold block at h; rw [e] at h; exact h

private lemma null_indep (S : Finset V) :
    principalNullity G S = S.card ↔ G.IsIndepSet (S : Set V) := by
  classical
  have h := rank_null G S
  constructor
  · intro full
    have zero : (block G S).rank = 0 := by omega
    have bot : LinearMap.range (block G S).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp zero
    intro i hi j hj _ edge
    let u : S := ⟨i, hi⟩; let v : S := ⟨j, hj⟩
    have van := LinearMap.range_eq_bot.mp bot
    have eq := congrArg (fun f : (S → K) →ₗ[K] (S → K) => f (Pi.single v 1) u) van
    change ((block G S) *ᵥ Pi.single v 1) u = 0 at eq
    rw [Matrix.mulVec_single_one] at eq; change A G i j = 0 at eq
    rw [atEdge G edge] at eq; exact one_ne_zero eq
  · intro ind
    have zero : block G S = 0 := by
      ext i j; change A G i.val j.val = 0
      by_cases eq : i.val = j.val
      · rw [eq, diag]
      · simp [apply_A, ind i.prop j.prop eq]
    rw [zero, Matrix.rank_zero, zero_add] at h; exact h

/-- **State-sum evaluation of the two-variable interlace polynomial.** For the subgraph
induced by $T$, sum $(x - 1)^{r(S)}(y - 1)^{n(S)}$ over all subsets $S\subseteq T$, where
$r(S)$ and $n(S)$ are the rank and nullity over $\mathbb F_2$ of its principal adjacency
matrix. The empty subset contributes one. Evaluation is available in any commutative ring.

Source: Arratia, Bollobás and Sorkin, [§1, equations (1)–(2), p. 2](https://arxiv.org/pdf/math/0209054v3#page=2). -/
public noncomputable def evalOn {R : Type*} [CommRing R] (T : Finset V) (x y : R) : R :=
  ∑ S ∈ T.powerset, (x - 1) ^ (S.card - principalNullity G S) * (y - 1) ^ (principalNullity G S)

private noncomputable abbrev term {R : Type*} [CommRing R] (x y : R) (S : Finset V) :=
  (x - 1) ^ (S.card - principalNullity G S) * (y - 1) ^ (principalNullity G S)

private lemma toggle_one [DecidableEq V] {a b : V} (ab : a ≠ b) {S : Finset V}
    (ha : a ∉ S) (hb : b ∉ S) :
    insert a S ∆ {a, b} = insert b S := by
  ext i; by_cases h : i = a <;> by_cases k : i = b <;> simp_all [mem_symmDiff]

private lemma toggle_two [DecidableEq V] {a b : V} (ab : a ≠ b) {S : Finset V}
    (ha : a ∉ S) (hb : b ∉ S) :
    insert a (insert b S) ∆ {a, b} = S := by
  ext i; by_cases h : i = a <;> by_cases k : i = b <;> simp_all [mem_symmDiff]

/-- **Two-variable edge-pivot reduction for the interlace polynomial.** Write $P$ for the
pivot of $G$ at $ab$, and let $T$ exclude both endpoints. On $T\cup\{a, b\}$ the interlace
polynomial of $G$ is the sum of those of $G$ and $P$ on $T\cup\{b\}$ plus
$((x - 1) ^ 2 - 1)$ times that of $P$ on $T$. The same endpoint is deleted in the first two
terms because this pivot interchanges endpoint neighborhoods.

Sources:
- Arratia, Bollobás and Sorkin, [Lemma 2, pp. 4–5](https://arxiv.org/pdf/math/0209054v3#page=4)
  and [Theorem 3, p. 5](https://arxiv.org/pdf/math/0209054v3#page=5). Their pivot differs from
  this one by transposing the endpoints, so deleting $b$ from their pivot corresponds to
  deleting $a$ here. -/
public theorem evalOn_pivot_recurrence [DecidableEq V] {a b : V} (h : G.Adj a b) (T : Finset V)
    (ha : a ∉ T) (hb : b ∉ T) {R : Type*} [CommRing R] (x y : R) :
    evalOn G (insert a (insert b T)) x y = evalOn G (insert b T) x y +
      evalOn (edgePivot G a b) (insert b T) x y +
        ((x - 1) ^ 2 - 1) * evalOn (edgePivot G a b) T x y := by
  classical
  let B := edgePivot G a b
  have ha' : a ∉ insert b T := by simp [ha, h.ne]
  have one (S : Finset V) (hs : S ∈ T.powerset) :
      term G x y (insert a S) = term B x y (insert b S) := by
    have sub := mem_powerset.mp hs; have na := notMem_mono sub ha; have nb := notMem_mono sub hb
    have eq := principalNullity_edgePivot G h (insert a S); rw [toggle_one h.ne na nb] at eq
    simp only [term, card_insert_of_notMem na, card_insert_of_notMem nb]; rw [← eq]
  have both (S : Finset V) (hs : S ∈ T.powerset) : term G x y (insert a (insert b S)) =
      (x - 1)^2 * term B x y S := by
    have sub := mem_powerset.mp hs; have na := notMem_mono sub ha; have nb := notMem_mono sub hb
    have nap : a ∉ insert b S := by simp [h.ne, na]
    have eq := principalNullity_edgePivot G h (insert a (insert b S))
    rw [toggle_two h.ne na nb] at eq
    have le := rank_null B S
    simp only [term, card_insert_of_notMem nap, card_insert_of_notMem nb, ← eq]; change
      (x - 1) ^ (S.card + 1 + 1 - principalNullity B S) * _ = _
    rw [show S.card + 1 + 1 - principalNullity B S = 2 + (S.card - principalNullity B S) by omega,
      pow_add]; ring
  have ins (U : Finset V) (i : V) (hi : i ∉ U) (F : Finset V → R) := sum_powerset_insert hi F
  change (∑ S ∈ (insert a (insert b T)).powerset, term G x y S) = _
  rw [ins _ a ha', ins _ b hb (fun S => term G x y (insert a S))]
  rw [sum_congr rfl one, sum_congr rfl both, ← mul_sum]
  change _ = (∑ S ∈ (insert b T).powerset, term G x y S) +
    (∑ S ∈ (insert b T).powerset, term B x y S) + ((x - 1) ^ 2 - 1) * ∑ S ∈ T.powerset, term B x y S
  rw [ins _ b hb (term B x y)]; ring

/-- **Pivot invariance of the full principal-nullity distribution.** Summing an arbitrary
weight depending only on nullity over all vertex subsets gives the same answer before
and after an edge pivot. In particular the number of subsets of each nullity, including
nonsingular subsets, is preserved. This does not assert two-variable pivot invariance.

Sources:
- Brijder and Hoogeboom, [Theorem 8, p. 8](https://arxiv.org/pdf/0912.0878v3#page=8) and its
  consequence: the pivot bijects corresponding classes of subsets of each nullity. The sum with
  any weight follows by reindexing. -/
public theorem sum_principalNullity_edgePivot [Fintype V] {a b : V} (h : G.Adj a b)
    {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) : (∑ S : Finset V, f (principalNullity (edgePivot G a b) S)) =
      ∑ S : Finset V, f (principalNullity G S) := by
  classical
  symm
  exact Fintype.sum_equiv ((symmDiff_left_involutive ({a, b} : Finset V)).toPerm _) _ _
    (fun S => congrArg f (principalNullity_edgePivot G h S).symm)

/-- **The interlace polynomial on the independent-set line.** At $x=1$ and $y=1+z$ the
state sum is the cardinality generating function for independent subsets of $T$, with
weight $z^{|S|}$. In particular, evaluation at $(1, 2)$ counts independent sets.

Source: Arratia, Bollobás and Sorkin, [§5, equation (14), p. 11](https://arxiv.org/pdf/math/0209054v3#page=11). -/
public theorem evalOn_independent {R : Type*} [CommRing R] (T : Finset V) (z : R)
    [DecidableRel G.Adj] [DecidableEq V] : evalOn G T 1 (1 + z) =
    ∑ S ∈ T.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V)), z ^ S.card := by
  classical
  rw [evalOn, sum_filter]; apply sum_congr rfl; intro S _; by_cases hi : G.IsIndepSet (S : Set V)
  · have eq := (null_indep G S).mpr hi; simp [eq, hi]
  · have ne := mt (null_indep G S).mp hi; have h := rank_null G S
    simp [hi, zero_pow (show S.card - principalNullity G S ≠ 0 by omega)]

/-- **Edgeless base case of the interlace reduction.** If the vertices of $T$ are pairwise
nonadjacent then the induced interlace polynomial is $y^{|T|}$, including the empty
vertex set where the value is one.

Source: Arratia, Bollobás and Sorkin, [Corollary 7, p. 7](https://arxiv.org/pdf/math/0209054v3#page=7). -/
public theorem evalOn_of_independent {R : Type*} [CommRing R] (T : Finset V)
    (h : G.IsIndepSet (T : Set V)) (x y : R) : evalOn G T x y = y ^ T.card := by
  classical
  have sub (S : Finset V) (hs : S ∈ T.powerset) : principalNullity G S = S.card :=
    (null_indep G S).mpr (fun _ i _ j => h ((mem_powerset.mp hs) i) ((mem_powerset.mp hs) j))
  unfold evalOn
  calc
    _ = ∑ S ∈ T.powerset, (y - 1)^S.card := sum_congr rfl fun S hs => by simp [sub S hs]
    _ = ∏ _ ∈ T, ((y - 1)+1) := by simpa using (prod_add_one (f := fun _ => y-1) T).symm
    _ = _ := by simp

private lemma erase_recurrence [DecidableEq V] {a b : V} (h : G.Adj a b) (T : Finset V)
    (ha : a ∈ T) (hb : b ∈ T) {R : Type*} [CommRing R] (x y : R) :
    evalOn G T x y = evalOn G (T.erase a) x y + evalOn (edgePivot G a b) (T.erase a) x y +
      ((x - 1) ^ 2 - 1) * evalOn (edgePivot G a b) ((T.erase a).erase b) x y := by
  have mem : b ∈ T.erase a := mem_erase.mpr ⟨h.ne.symm, hb⟩
  simpa only [insert_erase mem, insert_erase ha] using
    evalOn_pivot_recurrence G h ((T.erase a).erase b)
    (by simp [h.ne]) (by simp) x y

/-- **Deterministic pivot-edge selection.** On a finite ordered vertex set, choose the
least vertex with a neighbor in the set and then its least such neighbor. The returned
endpoints carry membership and adjacency proofs. An independent set has no pivot edge.

Source: Arratia, Bollobás and Sorkin, [Theorem 3, p. 5](https://arxiv.org/pdf/math/0209054v3#page=5),
allows any eligible edge; the order here specifies an implementation choice. -/
@[expose] public def computeOn.pick [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) :
    Option {p : V × V // p.1 ∈ T ∧ p.2 ∈ T ∧ G.Adj p.1 p.2} :=
  let L := T.filter fun a => (T.filter (G.Adj a)).Nonempty
  if h : L.Nonempty then
    let a := L.min' h
    let ha := mem_filter.mp (L.min'_mem h)
    let b := (T.filter (G.Adj a)).min' ha.2
    let hb := mem_filter.mp ((T.filter (G.Adj a)).min'_mem ha.2)
    some ⟨(a, b), ha.1, hb⟩
  else none

/-- **Fuel-bounded pivot evaluation.** Given a remaining depth, use the pivot recurrence
while there is fuel and the current set contains an edge; return the edgeless value
otherwise. Fuel at least the set size suffices; smaller fuel need not give the exact value.

Source: Arratia, Bollobás and Sorkin, [Theorem 3 and Corollary 7, pp. 5–7](https://arxiv.org/pdf/math/0209054v3#page=5),
for reduction and boundary values, not the fuel parameter. -/
@[expose] public def computeOn.go [LinearOrder V] {R : Type*} [CommRing R] (x y : R) :
    ℕ → (H : SimpleGraph V) → [DecidableRel H.Adj] → Finset V → R
  | 0, _, _, T => y ^ T.card
  | n+1, H, _, T => match computeOn.pick H T with
    | none => y ^ T.card
    | some p =>
      let B := edgePivot H p.val.1 p.val.2
      let _ : DecidableRel B.Adj := fun i j => by
        unfold B edgePivot localComplement; infer_instance
      let D := T.erase p.val.1
      computeOn.go x y n H D + computeOn.go x y n B D +
          ((x - 1) ^ 2 - 1) * computeOn.go x y n B (D.erase p.val.2)


/-- **Executable interlace evaluation by pivoting and vertex deletion.** Each recursive
call uses a strictly smaller vertex set. The vertex order chooses an edge deterministically;
the evaluation works in any commutative ring and does not require a matrix-rank oracle.

Source: Arratia, Bollobás and Sorkin, [Theorem 3 and Corollary 7, pp. 5–7](https://arxiv.org/pdf/math/0209054v3#page=5),
for the loopless pivot reduction and its edgeless base case. -/
@[expose] public def computeOn [LinearOrder V] [DecidableRel G.Adj] {R : Type*} [CommRing R]
    (T : Finset V) (x y : R) : R := computeOn.go x y T.card G T

private lemma pick_none [LinearOrder V] [DecidableRel G.Adj] (T : Finset V)
    (h : computeOn.pick G T = none) : G.IsIndepSet (T : Set V) := by
  intro i hi j hj _ edge
  have exist : (T.filter fun a => (T.filter (G.Adj a)).Nonempty).Nonempty :=
    ⟨i, mem_filter.mpr ⟨hi, j, mem_filter.mpr ⟨hj, edge⟩⟩⟩
  simp [computeOn.pick, exist] at h

private lemma run_eq [LinearOrder V] {R : Type*} [CommRing R] (x y : R) (n : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : Finset V) (h : T.card ≤ n) :
    computeOn.go x y n H T = evalOn H T x y := by
  induction n generalizing H T with
  | zero =>
    have e : T = ∅ := card_eq_zero.mp (by omega); subst T
    rw [evalOn_of_independent _ _ (by simp)]; rfl
  | succ n ih =>
    rw [computeOn.go]; split
    next hn => exact (evalOn_of_independent H T (pick_none H T hn) x y).symm
    next p _ =>
      rcases p with ⟨⟨a, b⟩, ha, hb, edge⟩; dsimp only
      have small : (T.erase a).card ≤ n := by
        have lt : (T.erase a).card < T.card := card_erase_lt_of_mem ha; omega
      let _ : DecidableRel (edgePivot H a b).Adj := fun i j => by
        unfold edgePivot localComplement; infer_instance
      rw [ih _ _ small, ih _ _ small, ih _ _ (card_le_card (erase_subset ..) |>.trans small)]
      exact (erase_recurrence H edge T ha hb x y).symm

/-- **Correctness of recursive interlace evaluation.** The deterministic pivot calculation
on $T$ equals the binary principal-rank and nullity state sum on all its vertex subsets.

Sources:
- Arratia, Bollobás and Sorkin,
  [Theorem 3 and Corollary 7, pp. 5–7](https://arxiv.org/pdf/math/0209054v3#page=5), for the
  reduction and the edgeless value. Correctness of the deterministic, fuel-bounded evaluator
  over a commutative ring is deduced here from these identities. -/
public theorem computeOn_eq_evalOn [LinearOrder V] [DecidableRel G.Adj] {R : Type*} [CommRing R]
    (T : Finset V) (x y : R) : computeOn G T x y = evalOn G T x y := run_eq x y T.card G T le_rfl

/-- **Integral bivariate interlace polynomial.** The two indeterminates are $X_0=x$ and
$X_1=y$. Use the whole vertex set of the graph and the binary ranks and nullities of
all induced adjacency matrices; the empty graph has polynomial $1$.

Source: Arratia, Bollobás and Sorkin, [§1, equation (1), p. 2](https://arxiv.org/pdf/math/0209054v3#page=2). -/
public noncomputable def polynomial [Fintype V] : MvPolynomial (Fin 2) ℤ :=
  evalOn G univ (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- **Evaluation of the formal interlace polynomial.** Sending its two indeterminates to
specified values in a commutative ring produces the state sum at those values.

Source: Arratia, Bollobás and Sorkin, [§1, equation (1), p. 2](https://arxiv.org/pdf/math/0209054v3#page=2). -/
public theorem polynomial_eval [Fintype V] {R : Type*} [CommRing R] (z : Fin 2 → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) z (polynomial G) = evalOn G univ (z 0) (z 1) := by
  simp only [polynomial, evalOn, map_sum, map_pow, map_mul, map_sub, map_one,
    MvPolynomial.eval₂Hom_X']

/-- **The independence polynomial as an interlace specialization.** As an identity in
$\mathbb Z[z]$, evaluation on the full graph at $(1, 1+z)$ gives its ordinary independence
polynomial, with the empty independent set included. No claw-freeness is assumed.

Source: Arratia, Bollobás and Sorkin, [§5, equation (14), p. 11](https://arxiv.org/pdf/math/0209054v3#page=11). -/
public theorem evalOn_eq_independencePoly [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    evalOn G univ 1 (1 + Polynomial.X) = MetaMathlibExt.independencePoly G := by
  classical
  rw [evalOn_independent]; ext k
  rw [MetaMathlibExt.independencePoly_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, powerset_univ]; rw [sum_boole]; norm_cast
  congr 1; ext S; simp [mem_indepSetFinset_iff, isNIndepSet_iff, and_comm, eq_comm]


/-- **Principal-nullity evaluation commutes with induced graph embeddings.** If $H$ is an
induced copy in $G$, the interlace state sum on a finite set of vertices of $H$ equals
that on its image in $G$. In particular, restricting the ground set in the reduction
formula is evaluation on the actual induced subgraph. An ordinary graph homomorphism
is not sufficient.

Sources:
- Arratia, Bollobás and Sorkin,
  [§1, (1)–(2), p. 2](https://arxiv.org/pdf/math/0209054v3#page=2), define the state sum by
  induced subgraphs. Reindexing the finite principal blocks and the subset sum gives this
  induced-embedding identity. -/
public theorem evalOn_embedding {W R : Type*} [CommRing R] {H : SimpleGraph W} (e : H ↪g G)
    (T : Finset W) (x y : R) : evalOn G (T.map e.toEmbedding) x y = evalOn H T x y := by
  classical
  unfold evalOn; rw [map_eq_image, powerset_image, sum_image]
  · apply sum_congr rfl; intro S _; rw [← map_eq_image, card_map, null_map G H e S]
  · exact (image_injective e.injective).injOn

/-- **Even binary rank of every induced simple graph.** The rank over $\mathbb F_2$ of
each finite principal adjacency block is even. Equivalently its size and its nullity
have the same parity. The hypothesis that the graph has no loops is essential.

Source: Arratia, Bollobás and Sorkin, [§1, p. 2, remark before equation (1)](https://arxiv.org/pdf/math/0209054v3#page=2). -/
public theorem even_principal_rank (S : Finset V) : Even (S.card - principalNullity G S) := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing G S with
  | ind n ih =>
    by_cases ind : G.IsIndepSet (S : Set V)
    · rw [(null_indep G S).mpr ind, ← n, Nat.sub_self]; exact ⟨0, rfl⟩
    have edge : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b := by
      by_contra! no; exact ind (fun _ ha _ hb _ => no _ ha _ hb)
    obtain ⟨a, ha, b, hb, adj⟩ := edge
    let D := (S.erase a).erase b
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨adj.ne.symm, hb⟩
    have sz : D.card+2 = S.card := by
      dsimp [D]; have h₁ := card_erase_add_one ha; have h₂ := card_erase_add_one hb'; omega
    have ins : insert a (insert b D) = S := by rw [insert_erase hb', insert_erase ha]
    have eq := principalNullity_edgePivot G adj S
    have tog : S ∆ {a, b} = D := by
      conv_lhs => rw [← ins]
      apply toggle_two adj.ne <;> simp [D, adj.ne]
    rw [tog] at eq
    let B := edgePivot G a b
    obtain ⟨k, hk⟩ := ih D.card (by omega) B D rfl
    have bound := rank_null B D; change principalNullity B D = principalNullity G S at eq
    exact ⟨k+1, by omega⟩

/-- **Edge pivot preserves the vertex-nullity specialization.** At $x=2$, the full interlace
polynomial depends only on the nullities of the induced subgraphs, and hence takes the
same value on a graph and on its pivot. In contrast, pivoting the middle edge of the
four-vertex path produces a four-cycle: at $(1,2)$ their independent-set counts are eight
and seven, respectively.

Sources:
- Arratia, Bollobás and Sorkin,
  [*The interlace polynomial of a graph*, Remark 18, p. 9](https://arxiv.org/pdf/math/0209045v2#page=9),
  prove invariance of the one-variable polynomial under edge pivot. Their
  [*A two-variable interlace polynomial*, §3, before Proposition 8, p. 8](https://arxiv.org/pdf/math/0209054v3#page=8)
  gives the counterexample for the full polynomial: pivot the three-edge path on its middle
  edge.
- Arratia, Bollobás and Sorkin,
  [§4, (13), p. 8 and Corollary 10, p. 9](https://arxiv.org/pdf/math/0209054v3#page=8), identify
  the $x=2$ specialization and record that Aigner and van der Holst independently obtained its
  nullity expansion.
- Brijder and Hoogeboom, [Theorem 8, p. 8](https://arxiv.org/pdf/0912.0878v3#page=8), for the
  stronger equality of the full nullity distributions. -/
public theorem evalOn_two_edgePivot [Fintype V] {R : Type*} [CommRing R] {a b : V} (h : G.Adj a b)
    (y : R) : evalOn (edgePivot G a b) univ 2 y = evalOn G univ 2 y := by
  simpa [evalOn, show (2 : R) - 1 = 1 by ring] using
    sum_principalNullity_edgePivot G h (fun k => (y - 1) ^ k)

end Interlace
end SimpleGraph
