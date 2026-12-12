/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# A finite common-eigenvector test for complex matrix families

Take ordered products of powers of the given matrices, with exponents below the dimension.
Stack all pairwise commutators of these products into a rectangular matrix. Its Gram matrix
is singular exactly when the family has a common eigenvector. The individual matrices need
not commute: their restrictions commute on the cyclic span produced by the proof.
-/

open Matrix
open scoped ComplexOrder

namespace Matrix.FamilyEigenvector

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- **Ordered power product of a finite matrix family.**

For an ordered family $A_1,\ldots,A_s$ of complex $n\times n$ matrices and a tuple of
nonnegative integers $k$, form $P_k=A_1^{k_1}\cdots A_s^{k_s}$ in that order. This is
the identity for an all-zero exponent tuple or an empty family.

Source: A. Jamiołkowski and G. Pastuszak, *Generalized Shemesh criterion, common invariant
subspaces and irreducible completely positive superoperators*, Linear and Multilinear Algebra
63 (2015), no. 2, 314–325, [DOI](https://doi.org/10.1080/03081087.2013.865734), read in
[arXiv:1306.0083v1, Theorem 2.4, p. 7 and Corollary 2.7, p. 9](https://arxiv.org/abs/1306.0083v1).
Theorem 2.4 uses these ordered products, not arbitrary words. -/
@[expose] public def word {s n : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℂ) (k : Fin s → ℕ) :
    Matrix (Fin n) (Fin n) ℂ := (List.ofFn fun i ↦ A i ^ k i).prod

private abbrev Exps (s n : ℕ) := {k : Fin s → Fin n // ∃ i, (k i).val ≠ 0}

private def comm {n : ℕ} (P Q : Mat n) := P * Q - Q * P

/-- **Gram matrix of the bounded ordered-product commutators.**

For a finite ordered complex matrix family $A_1,\ldots,A_s$ of size $n$, set
$P_k=A_1^{k_1}\cdots A_s^{k_s}$ with $0\le k_i<n$ and $k\ne0$. For every ordered pair of
such tuples let $C_{k,l}=P_kP_l-P_lP_k$. The matrix $K=\sum_{k,l}C_{k,l}^* C_{k,l}$ uses
the conjugate transpose and excludes the all-zero tuple in both indices.

Source: A. Jamiołkowski and G. Pastuszak, *Generalized Shemesh criterion, common invariant
subspaces and irreducible completely positive superoperators*, Linear and Multilinear Algebra
63 (2015), no. 2, 314–325, [DOI](https://doi.org/10.1080/03081087.2013.865734), read in
[arXiv:1306.0083v1, Theorem 2.4, p. 7 and Corollary 2.7, p. 9](https://arxiv.org/abs/1306.0083v1).
Corollary 2.7(2) specifies this finite sum. -/
@[expose] public noncomputable def gram {s n : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  let I := {k : Fin s → Fin n // ∃ i, (k i).val ≠ 0}
  let P (k : I) := word A (fun i ↦ (k.val i).val)
  exact ∑ k : I, ∑ l : I, let C := P k * P l - P l * P k; C.conjTranspose * C

/- The Gram matrix kills exactly the vectors killed by every word commutator. -/
private theorem gram_null_iff {s n : ℕ} (A : Fin s → Mat n) (x : Fin n → ℂ) :
    gram A *ᵥ x = 0 ↔ ∀ k l : Exps s n,
      comm (word A (fun i ↦ (k.val i).val)) (word A (fun i ↦ (l.val i).val)) *ᵥ x = 0 := by
  classical
  let C (k l : Exps s n) :=
    comm (word A (fun i ↦ (k.val i).val)) (word A (fun i ↦ (l.val i).val))
  let M : Matrix (Exps s n × Exps s n × Fin n) (Fin n) ℂ :=
    fun p j ↦ C p.1 p.2.1 p.2.2 j
  have hgram : gram A = M.conjTranspose * M := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [gram, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rfl
  rw [hgram, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  constructor
  · intro h k l
    exact funext fun i ↦ congrFun h (k, l, i)
  · intro h
    exact funext fun ⟨k, l, i⟩ ↦ congrFun (h k l) i

private lemma pow_on_vector {n : ℕ} (A : Mat n) {v : Fin n → ℂ} {μ : ℂ}
    (h : A *ᵥ v = μ • v) (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
      mul_comm μ, pow_succ]

private lemma word_on_vector {n s : ℕ} (A : Fin s → Mat n) (k : Fin s → ℕ) {v : Fin n → ℂ}
    (h : ∀ i, ∃ μ : ℂ, A i *ᵥ v = μ • v) : ∃ c : ℂ, word A k *ᵥ v = c • v := by
  induction s with
  | zero => exact ⟨1, by simp [word, List.ofFn_zero]⟩
  | succ s ih =>
    obtain ⟨c, hc⟩ := ih (fun i ↦ A i.succ) (fun i ↦ k i.succ) (fun i ↦ h i.succ)
    obtain ⟨μ, hμ⟩ := h 0
    refine ⟨c * μ ^ k 0, ?_⟩
    rw [word, List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    change A 0 ^ k 0 *ᵥ (word (fun i ↦ A i.succ) (fun i ↦ k i.succ) *ᵥ v) = _
    rw [hc, Matrix.mulVec_smul, pow_on_vector _ hμ, smul_smul]

private lemma comm_null_of_common {n s : ℕ} (A : Fin s → Mat n) {v : Fin n → ℂ}
    (h : ∀ i, ∃ μ : ℂ, A i *ᵥ v = μ • v) (k l : Fin s → ℕ) :
    comm (word A k) (word A l) *ᵥ v = 0 := by
  obtain ⟨a, ha⟩ := word_on_vector A k h
  obtain ⟨b, hb⟩ := word_on_vector A l h
  rw [comm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb, ha,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hb, ha, smul_smul, smul_smul, mul_comm a b, sub_self]

private lemma exists_pow_expansion {n : ℕ} (hn : 0 < n) (M : Mat n) (d : ℕ) :
    ∃ c : Fin n → ℂ, M ^ d = ∑ j, c j • M ^ (j : ℕ) := by
  have hdeg : M.charpoly.natDegree = n := by simp
  have hne : M.charpoly ≠ 1 := by
    intro h
    simp [h] at hdeg
    omega
  let p := (Polynomial.X ^ d : Polynomial ℂ) %ₘ M.charpoly
  have hp : p.natDegree < n := by
    rw [← hdeg]
    exact Polynomial.natDegree_modByMonic_lt _ M.charpoly_monic hne
  refine ⟨fun j ↦ p.coeff j, ?_⟩
  calc
    M ^ d = Polynomial.aeval M p := M.pow_eq_aeval_mod_charpoly d
    _ = ∑ j ∈ Finset.range n, p.coeff j • M ^ j := Polynomial.aeval_eq_sum_range' hp M
    _ = _ := Finset.sum_range (fun j ↦ p.coeff j • M ^ j)

private lemma exists_word_expansion {s n : ℕ} (hn : 0 < n) (A : Fin s → Mat n)
    (k : Fin s → ℕ) : ∃ c : (Fin s → Fin n) → ℂ,
      word A k = ∑ b, c b • word A (fun i ↦ (b i : ℕ)) := by
  classical
  choose c hc using fun i ↦ exists_pow_expansion hn (A i) (k i)
  let P := MultilinearMap.mkPiAlgebraFin ℂ s (Mat n)
  refine ⟨fun b ↦ ∏ i, c i (b i), ?_⟩
  calc
    word A k = P (fun i ↦ ∑ j, c i j • A i ^ (j : ℕ)) := congrArg P (funext hc)
    _ = ∑ b : Fin s → Fin n, P (fun i ↦ c i (b i) • A i ^ (b i : ℕ)) :=
      P.map_sum (fun i (j : Fin n) ↦ c i j • A i ^ (j : ℕ))
    _ = _ := Finset.sum_congr rfl fun b _ ↦ P.map_smul_univ _ _

/- To test whether all ordered word commutators annihilate `x`, it suffices to use
nonzero exponent tuples with every entry strictly below the matrix dimension. -/
private theorem unbounded_of_bounded {s n : ℕ} (A : Fin s → Mat n) (x : Fin n → ℂ)
    (h : ∀ k l : Exps s n,
      comm (word A (fun i ↦ (k.val i).val)) (word A (fun i ↦ (l.val i).val)) *ᵥ x = 0) :
    ∀ k l : Fin s → ℕ, comm (word A k) (word A l) *ᵥ x = 0 := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · exact fun _ _ ↦ Subsingleton.elim _ _
  have word_one (b : Fin s → Fin n) (hb : ¬ ∃ i, (b i).val ≠ 0) :
      word A (fun i ↦ (b i).val) = 1 := by
    push Not at hb
    simp [word, hb]
  have hb (b e : Fin s → Fin n) :
      comm (word A (fun i ↦ (b i).val)) (word A (fun i ↦ (e i).val)) *ᵥ x = 0 := by
    by_cases hb : ∃ i, (b i).val ≠ 0
    · by_cases he : ∃ i, (e i).val ≠ 0
      · exact h ⟨b, hb⟩ ⟨e, he⟩
      · simp [word_one e he, comm]
    · simp [word_one b hb, comm]
  have extend (F : Mat n →ₗ[ℂ] (Fin n → ℂ))
      (hF : ∀ b : Fin s → Fin n, F (word A (fun i ↦ (b i).val)) = 0) (k : Fin s → ℕ) :
      F (word A k) = 0 := by
    obtain ⟨c, hc⟩ := exists_word_expansion hn A k
    rw [hc, map_sum]
    simp [hF]
  let ev : Mat n →ₗ[ℂ] (Fin n → ℂ) := (Matrix.mulVecBilin ℂ ℂ).flip x
  let C := LinearMap.mul ℂ (Mat n) - (LinearMap.mul ℂ (Mat n)).flip
  intro k l
  refine extend (ev.comp (C.flip (word A l))) ?_ k
  intro b
  exact extend (ev.comp (C (word A (fun i ↦ (b i).val)))) (hb b) l

private lemma word_succ {s n : ℕ} (A : Fin (s + 1) → Mat n) (k : Fin (s + 1) → ℕ) :
    word A k = A 0 ^ k 0 * word (fun i ↦ A i.succ) (fun i ↦ k i.succ) := by
  simp only [word, List.ofFn_succ, List.prod_cons]

private lemma word_zero_cons {s n : ℕ} (A : Fin (s + 1) → Mat n) (u : Fin s → ℕ) :
    word A (Fin.cons 0 u) = word (fun i ↦ A i.succ) u := by
  simp [word_succ]

/- If all word commutators annihilate `x`, composing two words on `x` adds their exponents. -/
private theorem word_add_on {s n : ℕ} (A : Fin s → Mat n) (x : Fin n → ℂ)
    (h : ∀ k l : Fin s → ℕ, comm (word A k) (word A l) *ᵥ x = 0) :
    ∀ k l : Fin s → ℕ, word A k *ᵥ (word A l *ᵥ x) = word A (k + l) *ᵥ x := by
  induction s with
  | zero => simp [word]
  | succ s ih =>
    intro k l
    let B (i : Fin s) := A i.succ
    let u (i : Fin s) := k i.succ
    let v (i : Fin s) := l i.succ
    have hB (p q : Fin s → ℕ) : comm (word B p) (word B q) *ᵥ x = 0 := by
      simpa only [word_zero_cons, B] using h (Fin.cons 0 p) (Fin.cons 0 q)
    have swap : word B u *ᵥ (word A l *ᵥ x) = word A l *ᵥ (word B u *ᵥ x) := by
      simpa only [word_zero_cons, comm, sub_mulVec, sub_eq_zero, ← mulVec_mulVec, B] using
        h (Fin.cons 0 u) l
    calc
      word A k *ᵥ (word A l *ᵥ x) = A 0 ^ k 0 *ᵥ (word B u *ᵥ (word A l *ᵥ x)) := by
        rw [word_succ A k, ← mulVec_mulVec]
      _ = A 0 ^ k 0 *ᵥ (word A l *ᵥ (word B u *ᵥ x)) := by rw [swap]
      _ = A 0 ^ k 0 *ᵥ (A 0 ^ l 0 *ᵥ (word B (u + v) *ᵥ x)) := by
        rw [word_succ A l, ← mulVec_mulVec, ih B hB v u, add_comm v u]
      _ = word A (k + l) *ᵥ x := by
        have tail_add : (fun i : Fin s ↦ (k + l) i.succ) = u + v := by funext i; rfl
        rw [word_succ A (k + l), tail_add, Pi.add_apply, pow_add, ← mulVec_mulVec, ← mulVec_mulVec]

private lemma prod_ofFn_single {M : Type*} [Monoid M] {s : ℕ} (i : Fin s) (a : M) :
    (List.ofFn fun j : Fin s ↦ if j = i then a else 1).prod = a := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [List.ofFn_succ, List.ofFn_const]
    · simpa [List.ofFn_succ, Ne.symm (Fin.succ_ne_zero j)] using ih j

private lemma word_single {s n : ℕ} (A : Fin s → Mat n) (i : Fin s) :
    word A (fun j ↦ if j = i then 1 else 0) = A i := by
  have h : (fun j ↦ A j ^ (if j = i then 1 else 0 : ℕ)) =
      (fun j ↦ if j = i then A i else 1) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [word, h, prod_ofFn_single]

/- If ordered matrix words act additively in their exponents on a nonzero vector,
then the matrices have a common eigenvector. -/
private theorem exists_common_eigenvector_of_word_add {s n : ℕ} (A : Fin s → Mat n)
    {x : Fin n → ℂ} (hx : x ≠ 0) (hm : ∀ k l : Fin s → ℕ,
      word A k *ᵥ (word A l *ᵥ x) = word A (k + l) *ᵥ x) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, A i *ᵥ v = μ • v := by
  let u (k : Fin s → ℕ) := word A k *ᵥ x
  let e (i j : Fin s) : ℕ := if j = i then 1 else 0
  let F (i : Fin s) := (A i).mulVecLin
  have shift (i : Fin s) (k : Fin s → ℕ) : F i (u k) = u (e i + k) := by
    simpa only [F, mulVecLin_apply, u, e, word_single] using hm (e i) k
  let V := Submodule.span ℂ (Set.range u)
  have hxV : x ∈ V := by
    apply Submodule.subset_span
    exact ⟨0, by simp [u, word, List.ofFn_const]⟩
  let : Nontrivial V := ⟨⟨⟨x, hxV⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  have stable (i : Fin s) : V ≤ V.comap (F i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change F i (u k) ∈ V
    rw [shift]
    exact Submodule.subset_span ⟨_, rfl⟩
  let T (i : Fin s) : Module.End ℂ V := (F i).restrict (fun _ hy ↦ stable i hy)
  have commute (i j : Fin s) : Commute (T i) (T j) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    apply LinearMap.eqOn_span (f := (F i).comp (F j)) (g := (F j).comp (F i)) _ y.property
    rintro _ ⟨k, rfl⟩
    simp only [LinearMap.comp_apply, shift, add_left_comm (e i) (e j)]
  obtain ⟨χ, v, hv, hev⟩ := Module.End.exists_common_eigenvector_of_commute T commute
  exact ⟨v.val, fun h ↦ hv (Subtype.ext h), fun i ↦ ⟨χ i, congrArg Subtype.val (hev i)⟩⟩

/-- **Finite common-eigenvector criterion for complex matrix families.**

Let $A_1,\ldots,A_s$ be complex $n\times n$ matrices. For $0\le k_i<n$ with at least
one nonzero exponent, take $P_k=A_1^{k_1}\cdots A_s^{k_s}$ in the fixed order. Write
$C_{k,l}=P_kP_l-P_lP_k$ and $K=\sum_{k,l} C_{k,l}^* C_{k,l}$ over all ordered pairs of
these tuples. There is a nonzero $v$ with $A_iv=μ_i v$ for every $i$ if and only if $K$ is
singular. No global commutativity is assumed, and the eigenvalues $μ_i$ may differ.
The empty family in positive dimension admits every nonzero vector; in dimension zero no
nonzero vector exists and the determinant of the empty Gram matrix is one.

Source: A. Jamiołkowski and G. Pastuszak, *Generalized Shemesh criterion, common invariant
subspaces and irreducible completely positive superoperators*, Linear and Multilinear Algebra
63 (2015), no. 2, 314–325, [DOI](https://doi.org/10.1080/03081087.2013.865734), read in
[arXiv:1306.0083v1, Theorem 2.4, p. 7 and Corollary 2.7, p. 9](https://arxiv.org/abs/1306.0083v1).
Theorem 2.4 gives the unbounded kernel criterion and Corollary 2.7 makes it finite.
The proof is given here. -/
public theorem exists_common_eigenvector_iff_det_gram {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) ℂ) :
    (∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, A i *ᵥ v = μ • v) ↔ (gram A).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v, hv, (gram_null_iff A v).mpr (fun _ _ ↦ comm_null_of_common A he _ _)⟩
  · rintro ⟨x, hx, hK⟩
    have h := (gram_null_iff A x).mp hK
    exact exists_common_eigenvector_of_word_add A hx (word_add_on A x (unbounded_of_bounded A x h))

end Matrix.FamilyEigenvector
