/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-!
# Kernel dimension for the additive-folded linear root equation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), (17.22), p. 370. The exercise asks for a
homogeneous solution-space dimension bound over the prime field for k<p. Here the coefficient
argument includes k=p and a consequent affine-fiber bound.
-/

namespace Cslib.CodingTheory.AdditiveFoldedKernel

open Module Polynomial Finset

variable {F : Type*} [Field F] {s : ℕ}

/-- **Scaled forward difference.** Over any field $F$, this linear operator on $F[X]$ sends
$f$ to $X(f(X+1)-f(X))$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a),(f), pp. 368, 370. The book defines the
weighted difference on the prime-field polynomial ring. Here it is defined as a linear operator
over any field. -/
@[expose] public noncomputable def diff (F : Type*) [Field F] : Module.End F F[X] :=
  (LinearMap.mulLeft F X).comp (taylor 1 - LinearMap.id)

private lemma diff_le (f : F[X]) : (diff F f).natDegree ≤ f.natDegree := by
  change (X * (taylor 1 f - f)).natDegree ≤ f.natDegree
  by_cases he : taylor 1 f - f = 0
  · simp [he]
  have hf : f ≠ 0 := fun h ↦ he (by simp [h])
  have hd := degree_sub_lt_left (degree_taylor f 1) ((taylor_eq_zero 1 f).not.mpr hf)
    (leadingCoeff_taylor 1 f)
  rw [degree_taylor] at hd
  exact (natDegree_X_mul he).le.trans (natDegree_lt_natDegree he hd)

private lemma diff_term (a : F) (i : ℕ) :
    (diff F (C a * X ^ i)).coeff i = (i : F) * a := by
  have he : diff F (C a * X ^ i) = C a * (X * ((X + 1) ^ i - X ^ i)) := by
    change (X : F[X]) * (taylor (1 : F) (C a * X ^ i) - C a * X ^ i) = _
    rw [taylor_mul, taylor_C, taylor_X_pow, C_1]; ring
  rw [he, coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_sub, coeff_X_add_one_pow, Nat.choose_succ_self_right, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self i)), sub_zero, mul_comm]

private lemma diff_coeff {f : F[X]} {d : ℕ} (h : f.natDegree ≤ d) :
    (diff F f).coeff d = (d : F) * f.coeff d := by
  have he := congrArg (fun p ↦ (diff F p).coeff d)
    (f.as_sum_range_C_mul_X_pow' (n := d + 1) (by omega))
  calc
    _ = ∑ i ∈ range (d + 1), (diff F (C (f.coeff i) * X ^ i)).coeff d := by
      simpa only [map_sum, finsetSum_coeff] using he
    _ = (diff F (C (f.coeff d) * X ^ d)).coeff d := by
      apply sum_eq_single d
      · intro i hi hi'
        have hlt : i < d := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hi'
        apply coeff_eq_zero_of_natDegree_lt
        exact (diff_le _).trans_lt
          (((natDegree_C_mul_le ..).trans (natDegree_X_pow i).le).trans_lt hlt)
      · simp
    _ = _ := diff_term _ _

private lemma powers {f : F[X]} {d : ℕ} (h : f.natDegree ≤ d) (j : ℕ) :
    ((diff F ^ j) f).natDegree ≤ d ∧ ((diff F ^ j) f).coeff d = (d : F) ^ j * f.coeff d := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ⟨(diff_le _).trans ih.1, by rw [diff_coeff ih.1, ih.2, pow_succ', mul_assoc]⟩

/-- **Additive-folded root operator.** Over a field $F$, given $s$ polynomial coefficients
$A_j$, send a polynomial $f$ to $\sum_{j<s}A_j L^j(f)$, where $L(f)=X(f(X+1)-f(X))$ and
$L^0$ is the identity. This operator is linear over $F$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), (17.22), p. 370. The exercise uses a
homogeneous sum of iterated differences with polynomial multipliers over the prime field. Here
that sum is defined as a field-linear operator over a general field. -/
@[expose] public noncomputable def rootOp (A : Fin s → F[X]) : Module.End F F[X] :=
  ∑ j, (LinearMap.mulLeft F (A j)).comp (diff F ^ j.val)

/-- **Bounded-degree solution space.** For $s$ polynomials $A_j$ over a field and a natural
$k$, take the kernel of $f↦\sum_j A_j L^j(f)$ on polynomials of degree below $k$, where
$L(f)=X(f(X+1)-f(X))$. Its elements are actual bounded-degree polynomial solutions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), (17.22), p. 370. The exercise asks for the
dimension of bounded-degree prime-field solutions. Here the homogeneous solution set is
represented as the actual kernel on degree-below-k polynomials over any field. -/
@[expose] public noncomputable def solutions (A : Fin s → F[X]) (k : ℕ) :
    Submodule F (degreeLT F k) :=
  ((rootOp A).domRestrict (degreeLT F k)).ker

private lemma op_apply (A : Fin s → F[X]) (f : F[X]) :
    rootOp A f = ∑ j, A j * ((diff F ^ j.val) f) :=
  LinearMap.sum_apply ..

/-- **Highest possible coefficient of the root equation.** Over a field $F$, let $D$ bound
the degrees of $s$ coefficient polynomials $A_j$ and let $d$ bound the degree of the message
$f$. If $B(Z)=\sum_{j<s}[X^D]A_j\,Z^j$, the coefficient at $D+d$ of $\sum_j A_j L^j(f)$ is
$B(d)[X^d]f$, where $d$ is viewed in $F$ and $L(f)=X(f(X+1)-f(X))$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), (17.22), p. 370. The exercise hints at
inspecting high-order coefficients. Here the coefficient in degree D+d is explicitly proved
equal to the auxiliary leading-coefficient polynomial evaluated at d times the degree-d
coefficient of f. -/
public theorem top_coefficient (A : Fin s → F[X]) {D d : ℕ} (hD : ∀ i, (A i).natDegree ≤ D)
    (f : F[X]) (hd : f.natDegree ≤ d) :
    (rootOp A f).coeff (D + d) =
      (∑ j, C ((A j).coeff D) * X ^ j.val).eval (d : F) * f.coeff d := by
  simp only [op_apply, finsetSum_coeff, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
  apply sum_congr rfl
  intro i _
  obtain ⟨h, he⟩ := powers hd i.val
  rw [coeff_mul_add_eq_of_natDegree_le (hD i) h, he, mul_assoc]

private lemma bound {k : ℕ} (hinj : Function.Injective (fun i : Fin k ↦ (i.val : F)))
    (A : Fin s → F[X]) (hA : A ≠ 0) : finrank F (solutions A k) ≤ s - 1 := by
  classical
  let T := univ.filter fun j ↦ A j ≠ 0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hA
  have hT : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let D := T.sup (fun i ↦ (A i).natDegree)
  have hD (i) : (A i).natDegree ≤ D := by
    by_cases h : A i = 0
    · simp [h]
    · exact le_sup (s := T) (f := fun j ↦ (A j).natDegree) (mem_filter.mpr ⟨mem_univ _, h⟩)
  let B : F[X] := ∑ j, C ((A j).coeff D) * X ^ j.val
  have hB : B ≠ 0 := by
    obtain ⟨i, hi, h⟩ := T.exists_mem_eq_sup hT (fun j ↦ (A j).natDegree)
    intro he
    have hh := congrArg (fun f : F[X] ↦ f.coeff i.val) he
    have hiff (j : Fin s) : i.val = j.val ↔ j = i := Fin.val_inj.trans eq_comm
    simp only [B, finsetSum_coeff, coeff_C_mul_X_pow, hiff, sum_ite_eq', mem_univ, ite_true,
      coeff_zero] at hh
    change D = (A i).natDegree at h
    rw [h, coeff_natDegree] at hh
    exact leadingCoeff_ne_zero.mpr (mem_filter.mp hi).2 hh
  have hBs : B.natDegree ≤ s - 1 := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le ..).trans ((natDegree_X_pow ..).le.trans (by have := i.isLt; omega))
  let S := univ.filter fun i : Fin k ↦ B.eval (i.val : F) = 0
  have hc : S.card ≤ s - 1 := by
    apply le_trans _ ((Multiset.toFinset_card_le _).trans ((card_roots' B).trans hBs))
    apply card_le_card_of_injOn (fun i : Fin k ↦ (i.val : F))
    · intro i hi
      exact Multiset.mem_toFinset.mpr ((mem_roots hB).mpr (mem_filter.mp hi).2)
    · exact hinj.injOn
  let φ : solutions A k →ₗ[F] (S → F) :=
    LinearMap.pi fun i ↦
      ((lcoeff F i.val.val).comp (degreeLT F k).subtype).comp (solutions A k).subtype
  have hi : Function.Injective φ := by
    intro f f' hf
    by_contra hn
    let g := f.val.val - f'.val.val
    have hg : g ≠ 0 := fun h ↦ hn (Subtype.ext (Subtype.ext (sub_eq_zero.mp h)))
    let d := g.natDegree
    have htop : g.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hg
    have hroot : B.eval (d : F) = 0 := by
      have he : rootOp A g = 0 := by
        rw [show g = _ from rfl, map_sub, show rootOp A f.val.val = 0 from f.property,
          show rootOp A f'.val.val = 0 from f'.property, sub_self]
      have hz := (top_coefficient A hD g (d := d) le_rfl).symm
      rw [he, coeff_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_right htop
    have hdk := (natDegree_lt_iff_degree_lt hg).mpr
      (mem_degreeLT.mp ((degreeLT F k).sub_mem f.val.property f'.val.property))
    let I : S := ⟨⟨d, hdk⟩, mem_filter.mpr ⟨mem_univ _, hroot⟩⟩
    apply htop
    exact (coeff_sub _ _ _).trans (sub_eq_zero.mpr (congrFun hf I))
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Fintype.card_coe] at hdim
  exact hdim.trans hc

/-- **Dimension and size of the additive-folded kernel.** Let $p$ be prime and $0≤k≤p$.
Take $s$ polynomials $A_0,\ldots,A_{s-1}$ over $\mathbb F_p$, not all zero. The vector
space of degree-below-$k$ solutions of $\sum_{j<s} A_j L^j(f)=0$ has dimension at most
$\max(0,s-1)$ and contains at most $p^{\max(0,s-1)}$ polynomials. Here $L(f)=X(f(X+1)-f(X))$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), (17.22), p. 370. For 1≤k<p the exercise
asks for dimension at most s−1 in the homogeneous equation. Here the nonzero-multiplier
hypothesis gives that dimension bound and the corresponding p^(s−1) cardinality bound also at
k=p (and at cutoff zero). -/
public theorem kernel_bound {p k : ℕ} [Fact p.Prime] (hk : k ≤ p) (A : Fin s → (ZMod p)[X])
    (hA : A ≠ 0) :
    finrank (ZMod p) (solutions A k) ≤ s - 1 ∧ Nat.card (solutions A k) ≤ p ^ (s - 1) := by
  have hinj : Function.Injective (fun i : Fin k ↦ (i.val : ZMod p)) := by
    intro i j he
    have h := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hk),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hk), Fin.val_inj] using h
  have hd := bound hinj A hA
  refine ⟨hd, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hd

/-- **Affine root equation.** For a prime $p$, a degree cutoff $k≤p$, any $s$ coefficient
polynomials $A_j$ over $\mathbb F_p$ not all zero, and any polynomial $b$ over the same field,
the inhomogeneous equation $\sum_j A_j L^j(f)=b$ has at most $p^{\max(0,s-1)}$ solutions of
degree below $k$. Here $L(f)=X(f(X+1)-f(X))$; the fiber may be empty.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(f), p. 370 (asks for the homogeneous
dimension bound for 1≤k<p; the affine fiber bound, including k=p and an empty fiber, is proved
here). -/
public theorem fiber_bound {p k : ℕ} [Fact p.Prime] (hk : k ≤ p) (A : Fin s → (ZMod p)[X])
    (hA : A ≠ 0) (b : (ZMod p)[X]) :
    Nat.card {f : degreeLT (ZMod p) k // rootOp A f.val = b} ≤ p ^ (s - 1) := by
  let T := {f : degreeLT (ZMod p) k // rootOp A f.val = b}
  by_cases hT : Nonempty T
  · let u : T := Classical.choice hT
    let φ (x : T) : solutions A k := ⟨x.val - u.val, by
      change rootOp A (x.val.val - u.val.val) = 0
      rw [map_sub, x.property, u.property, sub_self]⟩
    have hi : Function.Injective φ := fun x y h ↦
      Subtype.ext (sub_left_injective (b := u.val) (congrArg Subtype.val h))
    have := Module.finite_of_finite (ZMod p) (M := solutions A k)
    exact (Nat.card_le_card_of_injective φ hi).trans (kernel_bound hk A hA).2
  · have : IsEmpty T := not_nonempty_iff.mp hT
    change Nat.card T ≤ _; simp

end Cslib.CodingTheory.AdditiveFoldedKernel
