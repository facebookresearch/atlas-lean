/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Polynomial.Inductions
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Order.Star.Real

/-!
# Polynomials representing the Moore–Penrose inverse

The distinct positive eigenvalues of the Gram matrix determine all polynomials representing
the pseudoinverse. The zero eigenvalue imposes no interpolation condition because the
polynomial is followed by multiplication by the transpose.
-/

namespace Matrix

open Polynomial Finset

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Distinct positive Gram eigenvalues.** These are the distinct strictly positive roots of
the characteristic polynomial of $A^T A$, without multiplicity.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review
of the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in
[arXiv:1110.6882v1](https://arxiv.org/pdf/1110.6882v1#page=10), Theorem 5.1 (38)–(40),
p. 10. The sum in (38) runs over the nonzero eigenvalues of $A^*A$. In (40), the Lagrange
projector products use all distinct eigenvalues, including zero when present. After right
multiplication by $A^T$, the polynomial's value at zero is unrestricted. -/
@[expose] public noncomputable def positiveGramEigenvalues (A : Matrix m n ℝ) : Finset ℝ :=
  (Aᵀ * A).charpoly.roots.toFinset.filter (0 < ·)

/-- **Gram interpolation modulus.** The monic polynomial $\pi_A$ is the product of $X-\beta$
over the distinct positive eigenvalues of $A^TA$. The empty product is one.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review
of the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in
[arXiv:1110.6882v1](https://arxiv.org/pdf/1110.6882v1#page=10), Theorem 5.1 (38)–(40),
p. 10. The modulus for polynomial representatives of the real pseudoinverse is defined here. -/
@[expose] public noncomputable def gramInterpolationModulus (A : Matrix m n ℝ) : ℝ[X] :=
  ∏ b ∈ A.positiveGramEigenvalues, (X - C b)

/-- **Canonical Gram inverse polynomial.** Let $S$ be the set of distinct positive eigenvalues
of $A^TA$, and put $\pi_A(X)=\prod_{\beta\in S}(X-\beta)$. The canonical polynomial is
$p_*(X)=(1-\pi_A(X)/\pi_A(0))/X$. The numerator has zero constant term, so division by $X$ is
exact. For $A=0$, the product is one and $p_*=0$.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review
of the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in
[arXiv:1110.6882v1](https://arxiv.org/pdf/1110.6882v1#page=10), Theorem 5.1 (38)–(40),
p. 10. The least-degree representative for a nonzero real matrix is defined here. -/
@[expose] public noncomputable def gramInversePolynomial (A : Matrix m n ℝ) : ℝ[X] :=
  let π := A.gramInterpolationModulus
  (1 - C (π.eval 0)⁻¹ * π).divX

namespace GramInverse

private abbrev G (A : Matrix m n ℝ) := Aᵀ * A

-- Multiplying by two Gram factors removes the rectangular pseudoinverse from the criterion.
omit [DecidableEq n] in
private theorem penrose (A : Matrix m n ℝ) (L : Matrix n n ℝ) :
    L * Aᵀ = A.moorePenrose ↔ L * G A * G A = G A := by
  let D := A.moorePenrose
  obtain ⟨h₁, h₂, h₃, h₄⟩ := A.isMoorePenroseInverse_moorePenrose
  change A * D * A = A at h₁; change D * A * D = D at h₂
  change (A * D)ᵀ = A * D at h₃; change (D * A)ᵀ = D * A at h₄
  have hd : G A * D = Aᵀ := by
    change (Aᵀ * A) * D = Aᵀ; rw [Matrix.mul_assoc, ← h₃, ← transpose_mul, h₁]
  have ha : D * A * Aᵀ = Aᵀ := by rw [← h₄, ← transpose_mul, ← Matrix.mul_assoc, h₁]
  have hj : G A * (D * (Dᵀ * D)) = D := by
    rw [← Matrix.mul_assoc, hd, ← Matrix.mul_assoc, ← transpose_mul, h₄, h₂]
  constructor
  · intro h
    calc
      _ = (L * Aᵀ) * A * Aᵀ * A := by simp only [G, Matrix.mul_assoc]
      _ = _ := by rw [h]; change D * A * Aᵀ * A = _; rw [ha]
  · intro h
    calc
      _ = L * G A * D := by rw [Matrix.mul_assoc, hd]
      _ = (L * G A * G A) * (D * (Dᵀ * D)) := by rw [Matrix.mul_assoc (L * G A), hj]
      _ = _ := by rw [h, hj]

private theorem diag_zero {M : Matrix n n ℝ} (h : M.IsHermitian) (p : ℝ[X]) :
    aeval M p = 0 ↔ ∀ i, p.eval (h.eigenvalues i) = 0 := by
  let f := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have hs : M = f (diagonal h.eigenvalues) := h.spectral_theorem
  have hd : aeval (diagonal h.eigenvalues) p = diagonal (fun i => p.eval (h.eigenvalues i)) := by
    let g : (n → ℝ) →ₐ[ℝ] Matrix n n ℝ := diagonalAlgHom ℝ
    change aeval (g h.eigenvalues) p = _
    rw [aeval_algHom_apply, aeval_pi_apply]; rfl
  calc
    aeval M p = 0 ↔ f (aeval (diagonal h.eigenvalues) p) = f 0 := by
      conv_lhs => rw [hs, aeval_algHom_apply]
      rw [map_zero]
    _ ↔ aeval (diagonal h.eigenvalues) p = 0 := f.injective.eq_iff
    _ ↔ _ := by rw [hd, diagonal_eq_zero, funext_iff]; rfl

omit [Fintype n] [DecidableEq n] in
private theorem psd (A : Matrix m n ℝ) : (G A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

private theorem mem_pos (A : Matrix m n ℝ) (b : ℝ) :
    b ∈ A.positiveGramEigenvalues ↔ (∃ i, (psd A).isHermitian.eigenvalues i = b) ∧ 0 < b := by
  rw [positiveGramEigenvalues, mem_filter, Multiset.mem_toFinset,
    (psd A).isHermitian.roots_charpoly_eq_eigenvalues]; simp

private theorem interp (A : Matrix m n ℝ) (p : ℝ[X]) :
    aeval (G A) p * Aᵀ = A.moorePenrose ↔ ∀ b ∈ A.positiveGramEigenvalues, p.eval b = b⁻¹ := by
  let h := (psd A).isHermitian
  have eqv := diag_zero h (p * X * X - X)
  simp only [map_sub, map_mul, aeval_X, eval_sub, eval_mul, eval_X, sub_eq_zero] at eqv
  rw [penrose, eqv]; constructor
  · intro h₁ b hb
    obtain ⟨⟨i, rfl⟩, hp⟩ := (mem_pos A _).mp hb
    have he := h₁ i; apply eq_inv_of_mul_eq_one_left
    exact mul_right_cancel₀ hp.ne' (he.trans (one_mul _).symm)
  · intro h₁ i
    let b := h.eigenvalues i
    change p.eval b * b * b = b
    by_cases hb : b = 0
    · simp [hb]
    · have hp : 0 < b := lt_of_le_of_ne ((psd A).eigenvalues_nonneg i) (Ne.symm hb)
      rw [h₁ b ((mem_pos A b).mpr ⟨⟨i, rfl⟩, hp⟩), inv_mul_cancel₀ hb, one_mul]

private theorem mod_zero (A : Matrix m n ℝ) : A.gramInterpolationModulus.eval 0 ≠ 0 := by
  classical
  rw [gramInterpolationModulus, eval_prod]; apply prod_ne_zero_iff.mpr; intro b hb
  simpa only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero] using ((mem_pos A b).mp hb).2.ne'

private theorem mod_root (A : Matrix m n ℝ) {b : ℝ} (hb : b ∈ A.positiveGramEigenvalues) :
    A.gramInterpolationModulus.eval b = 0 := by
  rw [gramInterpolationModulus, eval_prod]; exact prod_eq_zero hb (by simp)

private theorem canonical (A : Matrix m n ℝ) : ∀ b ∈ A.positiveGramEigenvalues,
    A.gramInversePolynomial.eval b = b⁻¹ := by
  let F := A.gramInterpolationModulus
  have h := X_mul_divX_add (1 - C (F.eval 0)⁻¹ * F)
  have hc : (1 - C (F.eval 0)⁻¹ * F).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, eval_mul, eval_C,
      inv_mul_cancel₀ (mod_zero A), sub_self]
  rw [hc, C_0, add_zero] at h
  intro b hb
  have he := congrArg (eval b) h
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, show F.eval b = 0 from mod_root A hb,
    mul_zero, sub_zero] at he
  apply eq_inv_of_mul_eq_one_left
  exact (mul_comm ..).trans he

private theorem mod_dvd (A : Matrix m n ℝ) (f : ℝ[X]) :
    A.gramInterpolationModulus ∣ f ↔ ∀ b ∈ A.positiveGramEigenvalues, f.eval b = 0 := by
  classical
  constructor
  · intro h b hb; obtain ⟨g, rfl⟩ := h; simp [eval_mul, mod_root A hb]
  · intro h; apply Finset.prod_dvd_of_coprime
    · exact fun a _ b _ hne => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    · intro b hb; exact dvd_iff_isRoot.mpr (h b hb)

private theorem nodes_nonempty (A : Matrix m n ℝ) (hA : A ≠ 0) :
    A.positiveGramEigenvalues.Nonempty := by
  classical
  by_contra! h
  have he : aeval (G A) (0 : ℝ[X]) * Aᵀ = A.moorePenrose := (interp A 0).mpr (by simp [h])
  have hz : A.moorePenrose = 0 := by simpa only [map_zero, Matrix.zero_mul] using he.symm
  have ht := A.isMoorePenroseInverse_moorePenrose.1
  simp [hz, hA.symm] at ht

private theorem mod_degree (A : Matrix m n ℝ) :
    A.gramInterpolationModulus.natDegree = A.positiveGramEigenvalues.card := by
  rw [gramInterpolationModulus, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]; simp

private theorem degree (A : Matrix m n ℝ) (hA : A ≠ 0) :
    A.gramInversePolynomial.natDegree = A.positiveGramEigenvalues.card - 1 := by
  classical
  let F := A.gramInterpolationModulus
  have hF : F.natDegree = A.positiveGramEigenvalues.card := mod_degree A
  have hpos : 0 < F.natDegree := hF ▸ card_pos.mpr (nodes_nonempty A hA)
  have hc : (C (F.eval 0)⁻¹ * F).natDegree = F.natDegree :=
    natDegree_C_mul (inv_ne_zero (mod_zero A))
  change (1 - C (F.eval 0)⁻¹ * F).divX.natDegree = _
  rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_sub_eq_right_of_natDegree_lt, hc, hF]
  rw [natDegree_one, hc]; exact hpos

end GramInverse

open GramInverse

/-- **Gram polynomials representing the pseudoinverse.** For a real rectangular matrix $A$,
let $S$ be the set of distinct positive eigenvalues of $G=A^TA$, and put
$\pi_A(X)=\prod_{\beta\in S}(X-\beta)$ and $p_*=(1-\pi_A/\pi_A(0))/X$.
A polynomial $p$ gives $p(G)A^T=A^+$ exactly when $p(\beta)=1/\beta$ for each $\beta\in S$.
Equivalently, $p-p_*$ is divisible by $\pi_A$. There is no interpolation condition at zero.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review
of the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in
[arXiv:1110.6882v1](https://arxiv.org/pdf/1110.6882v1#page=10), Theorem 5.1 (38)–(40),
p. 10. The sum in (38) runs over the nonzero eigenvalues of $A^*A$. In (40), the Lagrange
projector products use all distinct eigenvalues, including zero when present. After right
multiplication by $A^T$, the polynomial's value at zero is unrestricted. The residue-class
characterization for real matrices is derived here. -/
public theorem gramPolynomial_represents_iff (A : Matrix m n ℝ) (p : ℝ[X]) :
    (aeval (Aᵀ * A) p * Aᵀ = A.moorePenrose ↔
      ∀ b ∈ A.positiveGramEigenvalues, p.eval b = b⁻¹) ∧
    (aeval (Aᵀ * A) p * Aᵀ = A.moorePenrose ↔
      A.gramInterpolationModulus ∣ p - A.gramInversePolynomial) := by
  refine ⟨interp A p, ?_⟩
  rw [interp, mod_dvd]; exact forall_congr' fun b => forall_congr' fun hb => by
    rw [eval_sub, sub_eq_zero, canonical A b hb]

/-- **Unique least-degree Gram inverse polynomial.** Let $A$ be a nonzero real matrix and $S$
the set of distinct positive eigenvalues of $A^TA$. Put $\pi_A(X)=\prod_{\beta\in S}(X-\beta)$
and $p_*=(1-\pi_A/\pi_A(0))/X$. Then $p_*$ represents the pseudoinverse, meaning
$p_*(A^TA)A^T=A^+$, and has degree exactly $|S|-1$. Every other polynomial representing the
pseudoinverse has degree at least $|S|$.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review
of the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in
[arXiv:1110.6882v1](https://arxiv.org/pdf/1110.6882v1#page=10), Theorem 5.1 (38)–(40),
p. 10. The authors construct a Gram polynomial for nonzero matrices. The exact minimal degree
and uniqueness are derived here. -/
public theorem gramInversePolynomial_unique_minDegree (A : Matrix m n ℝ) (hA : A ≠ 0) :
    aeval (Aᵀ * A) A.gramInversePolynomial * Aᵀ = A.moorePenrose ∧
    A.gramInversePolynomial.natDegree = A.positiveGramEigenvalues.card - 1 ∧
    ∀ p : ℝ[X], aeval (Aᵀ * A) p * Aᵀ = A.moorePenrose → p ≠ A.gramInversePolynomial →
      A.positiveGramEigenvalues.card ≤ p.natDegree := by
  classical
  refine ⟨(interp A _).mpr (canonical A), degree A hA, fun p hp hne => ?_⟩
  have hd := natDegree_le_of_dvd ((gramPolynomial_represents_iff A p).2.mp hp) (sub_ne_zero.mpr hne)
  rw [mod_degree] at hd
  have ht := (natDegree_sub_le p A.gramInversePolynomial); rw [degree A hA] at ht
  have hs := card_pos.mpr (nodes_nonempty A hA); omega

/-- **The zero matrix imposes no polynomial constraint.** Its set of positive Gram eigenvalues
is empty, its interpolation modulus is one, its canonical polynomial $p_*$ is zero, and every
polynomial gives the zero pseudoinverse.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review
of the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in
[arXiv:1110.6882v1](https://arxiv.org/pdf/1110.6882v1#page=10), Theorem 5.1 (38)–(40),
p. 10, assume a nonzero matrix. The empty-node case is proved here. -/
public theorem gramPolynomial_zero (p : ℝ[X]) : let A := (0 : Matrix m n ℝ)
    A.positiveGramEigenvalues = ∅ ∧ A.gramInterpolationModulus = 1 ∧
    A.gramInversePolynomial = 0 ∧ aeval (Aᵀ * A) p * Aᵀ = A.moorePenrose := by
  classical
  let A := (0 : Matrix m n ℝ)
  have hs : A.positiveGramEigenvalues = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro b hb
    have h := (interp A 0).mp (by simp [A]) b hb
    have hn := inv_ne_zero ((mem_pos A b).mp hb).2.ne'
    exact hn (by simpa using h.symm)
  have hm : A.gramInterpolationModulus = 1 := by simp [gramInterpolationModulus, hs]
  refine ⟨hs, hm, ?_, by simp⟩
  change (1 - C (A.gramInterpolationModulus.eval 0)⁻¹ * A.gramInterpolationModulus).divX = 0
  simp [hm]

end Matrix
