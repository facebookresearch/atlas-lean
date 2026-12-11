/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Forts and exact supports of null vectors

An outside vertex cannot have just one neighbor in the support of a null vector. Conversely,
choose the outside-to-inside edge entries row by row to cancel that row, copy them across
the diagonal, and then use the free diagonal entries to cancel the inside rows. Over the
two-element field the cancellation condition is evenness rather than mere non-uniqueness.
-/

namespace SimpleGraph

open Finset Matrix

variable {V : Type*} (G : SimpleGraph V)

/-- **Fort in a finite graph.** A nonempty set of vertices is a fort when no vertex outside
it has exactly one neighbor in the set: for each inside neighbor of an outside vertex there
is a second, different inside neighbor. This definition also makes sense on infinite graphs.

Source: Cameron, Hogben, Kenter, Mojallal and Schuerger, *Forts, (fractional) zero forcing,
and Cartesian products of graphs*, [§1 before Theorem 1.3, p. 2](https://arxiv.org/pdf/2310.17904#page=2),
for finite graphs. -/
@[expose] public def IsForcingFort (F : Set V) : Prop := F.Nonempty ∧ ∀ i ∉ F, ∀ j ∈ F, G.Adj i j →
  ∃ k ∈ F, k ≠ j ∧ G.Adj i k

/-- **Matrix with off-diagonal pattern prescribed by a simple graph.** Away from the
diagonal, an entry is nonzero exactly at an edge of the graph. No restriction on diagonal
entries or on equality of opposite entries is included.

Source: Deaett, Furst, Hutchens and Mitchell, *A matroid characterization of the
combinatorially symmetric maximum nullity of a graph*, [§2, p. 3](https://arxiv.org/pdf/2611.01102#page=3),
for real matrices. Here the pattern only requires a coefficient type with zero. -/
@[expose] public def HasOffDiagPattern {K : Type*} [Zero K] (A : Matrix V V K) : Prop :=
  ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)

private lemma off_zero {K : Type*} [Zero K] {A : Matrix V V K} (pat : G.HasOffDiagPattern A)
    {i j} (ne : i ≠ j) (no : ¬G.Adj i j) : A i j = 0 := by
  by_contra nz; exact no ((pat i j ne).mp nz)

/-- **A nonzero null vector is supported on a fort.** In a finite simple graph, prescribe
the off-diagonal nonzero entries by adjacency and leave the diagonal free. Over a semiring without
zero divisors, the support of every nonzero vector killed by the matrix is a fort. Numerical
symmetry is not required.

Source: Furst, Hutchens, Mitchell and Zhang, *Compatible Forts and Maximum Nullity of a Graph*,
[Proposition 2.2, p. 3](https://arxiv.org/pdf/2407.03492v1#page=3), for a real matrix with
symmetric pattern; their argument credits Deaett et al. The version over a semiring without zero
divisors is derived here by the same row argument. -/
public theorem HasOffDiagPattern.fort_of_kernel [Fintype V] {K : Type*} [Semiring K]
    [NoZeroDivisors K] {A : Matrix V V K} (pat : G.HasOffDiagPattern A)
    {x : V → K} (nz : x ≠ 0) (ker : A *ᵥ x = 0) :
    G.IsForcingFort (Function.support x) := by
  classical
  refine ⟨Function.support_nonempty_iff.mpr nz, ?_⟩; intro i hi j hj adj; by_contra! no
  have xi : x i = 0 := not_not.mp hi
  have zero : A i j * x j = 0 := by
    have h := congrFun ker i; change (∑ k, A i k * x k) = 0 at h
    rw [sum_eq_single j] at h
    · exact h
    · intro k _ kj; by_cases ik : i = k
      · subst k; simp [xi]
      · by_cases xk : x k = 0
        · simp [xk]
        · rw [off_zero G pat ik (no k xk kj), zero_mul]
    · simp
  exact (mul_ne_zero ((pat i j adj.ne).mpr adj) hj) zero

/-- **Every fort transversal bounds the geometric multiplicity of each eigenvalue.** For a
finite simple graph, fix any set of vertices $S$ meeting every fort. If a square matrix $A$
over a field has the graph's exact off-diagonal zero pattern, restriction to $S$ determines
each eigenvector for a fixed eigenvalue. Thus every eigenspace, including the kernel, has
dimension at most $|S|$. This is geometric multiplicity; diagonalizability is not assumed.

Source: AIM Minimum Rank – Special Graphs Work Group, Proposition 2.4, as restated by
Barioli et al., [Theorem 1.2, p. 4](https://arxiv.org/pdf/1003.2028#page=4), for symmetric
maximum nullity, and Brimkov, Fast and Hicks,
[Theorem 4, p. 12](https://arxiv.org/pdf/1704.02065v2#page=12), for fort transversals.
The eigenspace bound for an individual patterned matrix over any field, without numerical
symmetry, is derived here by subtracting a scalar diagonal. -/
public theorem HasOffDiagPattern.eigenspace_bound [Fintype V] {K : Type*} [Field K]
    {A : Matrix V V K} (pat : G.HasOffDiagPattern A) (S : Finset V)
    (hit : ∀ F : Set V, G.IsForcingFort F → ¬Disjoint (S : Set V) F) (μ : K) :
    Function.Injective (fun x : Module.End.eigenspace A.mulVecLin μ => fun i : S => x.val i.val) ∧
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤ S.card := by
  classical
  let f : Module.End.eigenspace A.mulVecLin μ →ₗ[K] (S → K) :=
    { toFun := fun x i => x.val i.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let B := A - μ • (1 : Matrix V V K)
  have patB : G.HasOffDiagPattern B := by
    intro i j ne
    simpa [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne ne] using pat i j ne
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr (by
    intro x zero; apply Subtype.ext; by_contra nz
    have eig := Module.End.mem_eigenspace_iff.mp x.prop
    change A *ᵥ x.val = μ • x.val at eig
    have ker : B *ᵥ x.val = 0 := by
      simp only [B, sub_mulVec, smul_mulVec, one_mulVec, eig, sub_self]
    exact hit _ (patB.fort_of_kernel G nz ker) (Set.disjoint_left.mpr
      (fun i hi hn => hn (congrFun zero ⟨i, hi⟩))))
  refine ⟨inj, ?_⟩
  simpa [Module.finrank_fintype_fun_eq_card] using f.finrank_le_finrank_of_injective inj

variable [DecidableRel G.Adj]
private abbrev active (F : Finset V) (i : V) := F.filter (G.Adj i)

private lemma fort_card {F : Finset V} : G.IsForcingFort (F : Set V) ↔
    F.Nonempty ∧ ∀ i ∉ F, (active G F i).card ≠ 1 := by
  classical
  constructor
  · rintro ⟨non, other⟩; refine ⟨non, fun i hi one => ?_⟩
    obtain ⟨j, single⟩ := card_eq_one.mp one
    have mem : j ∈ active G F i := single ▸ mem_singleton_self _
    obtain ⟨k, hk, ne, adj⟩ := other i hi j (mem_filter.mp mem).1 (mem_filter.mp mem).2
    have km := mem_filter.mpr ⟨hk, adj⟩
    change k ∈ active G F i at km; rw [single, mem_singleton] at km
    exact ne km
  · rintro ⟨non, all⟩; refine ⟨non, fun i hi j hj adj => ?_⟩
    by_contra! no; apply all i hi; apply card_eq_one.mpr; refine ⟨j, ?_⟩; ext k
    simp only [active, mem_filter, mem_singleton]; constructor
    · rintro ⟨km, edge⟩; by_contra ne; exact no k km ne edge
    · rintro rfl; exact ⟨hj, adj⟩

-- Split a nonzero summand into two nonzero summands to increase the support by one.
-- This uses only one scalar different from both zero and one, not characteristic zero.
private lemma cancel_weights {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (ht' : t ≠ 1)
    (s : Finset V) (hs : s.card ≠ 1) : ∃ y : V → K, (∀ i ∈ s, y i ≠ 0) ∧ ∑ i ∈ s, y i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    have non : s.Nonempty := by by_contra! e; subst s; simp at hs
    obtain ⟨j, hj⟩ := non
    by_cases one : s.card = 1
    · obtain ⟨k, eq⟩ := card_eq_one.mp one
      have jk : j = k := by simpa [eq] using hj
      subst k
      subst s; refine ⟨fun k => if k = i then 1 else -1, ?_, ?_⟩
      · intro k hk; by_cases h : k = i <;> simp [h]
      · have ne : j ≠ i := fun h => hi (by simp [h]); simp [hi, ne]
    · obtain ⟨y, yn, ys⟩ := ih one
      let z (k : V) := if k = i then t * y j else if k = j then (1 - t) * y j else y k
      have ne : i ≠ j := fun h => hi (h ▸ hj)
      refine ⟨z, ?_, ?_⟩
      · intro k hk; rcases mem_insert.mp hk with rfl | hk
        · simpa [z] using mul_ne_zero ht (yn j hj)
        · have ki : k ≠ i := fun h => hi (h ▸ hk)
          by_cases kj : k = j <;>
            simp [z, ki, kj, ne.symm, sub_ne_zero.mpr ht'.symm, yn _ hk, yn j hj]
      · have same : ∑ k ∈ s.erase j, z k = ∑ k ∈ s.erase j, y k := by
          apply sum_congr rfl; intro k hk
          simp [z, (mem_erase.mp hk).1, show k ≠ i from fun h => hi (h ▸ mem_of_mem_erase hk)]
        rw [sum_insert hi, ← sum_erase_add s z hj, same, ← sum_erase_add s y hj] at *
        simp [z, Ne.symm ne]; linear_combination ys

-- Choose the entries straddling F so their contributions cancel in every outside row.
-- Entries inside F are free except for the zero pattern, and their row sums are corrected
-- using the free diagonal. This produces an exactly symmetric witness.
private lemma realize [Fintype V] {K : Type*} [Field K] (F : Finset V) (x : V → K)
    (support : ∀ i, i ∈ F ↔ x i ≠ 0) (w : V → V → K)
    (nz : ∀ i ∉ F, ∀ j ∈ active G F i, w i j ≠ 0) (sums : ∀ i ∉ F, ∑ j ∈ active G F i, w i j = 0) :
    ∃ A : Matrix V V K, G.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0 := by
  classical
  let a (i j : V) : K := if G.Adj i j then
    if i ∈ F then (if j ∈ F then 1 else w j i / x i) else (if j ∈ F then w i j / x j else 1)
    else 0
  let d (i : V) := if i ∈ F then -(∑ j, a i j * x j) / x i else 0
  let A : Matrix V V K := Matrix.of a + diagonal d
  have sym (i j : V) : a i j = a j i := by by_cases hi : i ∈ F <;> by_cases hj : j ∈ F <;>
    simp [a, hi, hj, G.adj_comm j i]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j ne; change a i j + diagonal d i j ≠ 0 ↔ _; rw [diagonal_apply_ne _ ne, add_zero]
    by_cases edge : G.Adj i j
    · by_cases hi : i ∈ F <;> by_cases hj : j ∈ F <;>
        simp [a, edge, hi, hj, (support _).mp, nz, active, edge.symm]
    · simp [a, edge]
  · ext i j; simp only [transpose_apply, A, Matrix.add_apply, of_apply, diagonal_apply]
    rw [sym]; by_cases h : i = j <;> simp [h, Ne.symm]
  · funext i; change (((Matrix.of a + diagonal d) *ᵥ x) i) = 0
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]; change (∑ j, a i j * x j) + d i * x i = 0
    by_cases hi : i ∈ F
    · simp [d, hi, (support i).mp hi]
    · have xi (j : V) (hj : j ∉ F) : x j = 0 := by simpa using (support j).not.mp hj
      have term (j : V) : a i j * x j = if j ∈ active G F i then w i j else 0 := by
        by_cases hj : j ∈ F <;> by_cases edge : G.Adj i j <;>
          simp [a, hi, hj, edge, active, (support j).mp, xi]
      simp_rw [term]; simpa only [d, ite_false, hi, zero_mul, add_zero, ← sum_filter,
        filter_mem_eq_inter, univ_inter] using sums i hi

omit [DecidableRel G.Adj] in
/-- **Prescribed null vector on a fort over fields with more than two elements.** Let $G$
be a finite simple graph and $x$ a nonzero vector over a field containing an element other
than zero and one. Its support is a fort exactly when there is a symmetric matrix with
nonzero off-diagonal entries precisely on the edges of $G$ and with $Ax=0$.

Source: Deaett, Fallat, Furst, Hutchens, Mitchell and Zhang, *Sparks of symmetric matrices
and their graphs*, [Theorem 2.2, p. 594](https://par.nsf.gov/servlets/purl/10512386#page=4),
for the real symmetric statement. The extension to fields with more than two elements is
derived here, using a zero-sum list of nonzero weights for each outside row. -/
public theorem fort_iff_symmetric_kernel [Fintype V] {K : Type*} [Field K]
    (third : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (x : V → K) (nx : x ≠ 0) :
    G.IsForcingFort (Function.support x) ↔
      ∃ A : Matrix V V K, G.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0 := by
  classical
  constructor
  · intro fort; let F := univ.filter (fun i => x i ≠ 0)
    have support (i) : i ∈ F ↔ x i ≠ 0 := by simp [F]
    have hf : G.IsForcingFort (F : Set V) := by
      convert fort using 1; ext; simp [F, Function.mem_support]
    obtain ⟨t, ht, ht'⟩ := third
    have outside (i : V) : ∃ y : V → K, i ∉ F →
        (∀ j ∈ active G F i, y j ≠ 0) ∧ ∑ j ∈ active G F i, y j = 0 := by
      by_cases hi : i ∈ F
      · exact ⟨0, fun h => (h hi).elim⟩
      obtain ⟨y, hy⟩ := cancel_weights t ht ht' (active G F i) (((fort_card G).mp hf).2 i hi)
      exact ⟨y, fun _ => hy⟩
    choose w hw using outside
    exact realize G F x support w (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2)
  · rintro ⟨A, pat, _, ker⟩; exact pat.fort_of_kernel G nx ker

/-- **Binary-field replacement for the fort support criterion.** For a finite simple graph
and a vector over the two-element field, a symmetric matrix with the graph's off-diagonal
pattern can kill the vector exactly when every vertex outside its support has an even number
of neighbors in the support. The zero vector is allowed. In particular, having no outside
vertex with exactly one inside neighbor is not sufficient over the binary field.

Source: Deaett, Furst, Hutchens and Mitchell, *A matroid characterization of the
combinatorially symmetric maximum nullity of a graph*, [Theorem 2.3, p. 4](https://arxiv.org/pdf/2611.01102#page=4),
for the real fort-support theorem. The binary parity criterion is derived here from the row
equations; it is not a claim of that theorem. -/
public theorem binary_symmetric_kernel_iff [Fintype V] (x : V → ZMod 2) :
    (∃ A : Matrix V V (ZMod 2), G.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0) ↔
      ∀ i, x i = 0 → Even ((G.neighborFinset i).filter (fun j => x j ≠ 0)).card := by
  classical
  let F := univ.filter (fun i => x i ≠ 0)
  have supp (i : V) : i ∈ F ↔ x i ≠ 0 := by simp [F]
  have same (i : V) : active G F i = (G.neighborFinset i).filter (fun j => x j ≠ 0) := by
    ext j; simp [active, F, and_comm]
  have one (z : ZMod 2) : z ≠ 0 → z = 1 := by decide +revert
  constructor
  · rintro ⟨A, pat, _, ker⟩ i hi
    have term (j : V) : A i j * x j = if j ∈ active G F i then 1 else 0 := by
      by_cases eq : i = j
      · subst j; simp [hi, active, F]
      by_cases adj : G.Adj i j
      · by_cases nz : x j ≠ 0
        · simp [active, F, adj, one _ ((pat i j eq).mpr adj), one _ nz]
        · simp [active, F, not_not.mp nz]
      · simp [active, F, adj, off_zero G pat eq adj]
    have h := congrFun ker i; change ∑ j, A i j * x j = 0 at h; simp_rw [term] at h
    apply ZMod.natCast_eq_zero_iff_even.mp; rw [← same]
    simpa only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      using h
  · intro even; refine realize G F x supp (fun _ _ => 1) (by simp) (fun i hi => ?_)
    have parity := even i (not_not.mp ((supp i).not.mp hi))
    simpa [same, ZMod.natCast_eq_zero_iff_even] using parity

end SimpleGraph
