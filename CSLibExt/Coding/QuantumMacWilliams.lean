/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.QuantumCodeDistance
public import CSLibExt.QuantumInformation.PauliExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The quantum MacWilliams identity

The homogeneous Shor–Laflamme enumerators sum over phase-free Pauli labels. A label
of weight $d$ contributes to the coefficient of $x^{n-d}y^d$. Conjugation acts on a
Pauli basis element by a sign. The signed sum over the four single-qubit errors
is $x+3y$ at an identity site and $x-y$ at a nonidentity site.

Source: P. Shor and R. Laflamme, *Quantum analog of the MacWilliams identities for
classical coding theory*, Phys. Rev. Lett. 78 (1997), 1600–1602,
arXiv:quant-ph/9610040, equations (1), (3)–(8), and (14).
-/

@[expose] public section

namespace Cslib.CodingTheory.QuantumCode

open MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open scoped Matrix

private abbrev Bits (n : ℕ) := Fin n → ZMod 2
private abbrev Labels (n : ℕ) := Bits n × Bits n
private abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- The homogeneous trace-normalized Shor–Laflamme $A$ enumerator (product of traces):
$$A(x,y) = \frac{1}{\operatorname{Tr} O_1 \operatorname{Tr} O_2} \sum_{p} x^{n-\mathrm{wt}(p)}
y^{\mathrm{wt}(p)} \operatorname{Tr}(\sigma_p O_1) \operatorname{Tr}(\sigma_p^\dagger O_2),$$
the sum over Pauli labels $p \in (\mathbb{Z}/2)^n \times (\mathbb{Z}/2)^n$, where $\sigma_p$ is
`hermPauli` evaluated at $p = (p_1, p_2)$, $\sigma_p^\dagger$ its conjugate transpose and
$\mathrm{wt}(p)$ is `pauliWeight` evaluated at $p$. Its value is $0$ when
$\operatorname{Tr} O_1 \operatorname{Tr} O_2 = 0$. -/
noncomputable def shorLaflammeA {n : ℕ} (O₁ O₂ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (x y : ℂ) : ℂ :=
  (∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
    x ^ (n - pauliWeight p.1 p.2) * y ^ pauliWeight p.1 p.2 *
      (Matrix.trace (hermPauli p.1 p.2 * O₁) * Matrix.trace ((hermPauli p.1 p.2)ᴴ * O₂))) /
    (Matrix.trace O₁ * Matrix.trace O₂)

/-- The homogeneous trace-normalized Shor–Laflamme $B$ enumerator (trace after conjugation):
$$B(x,y) = \frac{1}{\operatorname{Tr}(O_1 O_2)} \sum_{p} x^{n-\mathrm{wt}(p)} y^{\mathrm{wt}(p)}
\operatorname{Tr}(\sigma_p O_1 \sigma_p^\dagger O_2),$$
the sum over Pauli labels $p \in (\mathbb{Z}/2)^n \times (\mathbb{Z}/2)^n$, with $\sigma_p$,
$\sigma_p^\dagger$ and $\mathrm{wt}(p)$ as for `shorLaflammeA`. Its value is $0$ when
$\operatorname{Tr}(O_1 O_2) = 0$. -/
noncomputable def shorLaflammeB {n : ℕ} (O₁ O₂ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (x y : ℂ) : ℂ :=
  (∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
    x ^ (n - pauliWeight p.1 p.2) * y ^ pauliWeight p.1 p.2 *
      Matrix.trace (hermPauli p.1 p.2 * O₁ * (hermPauli p.1 p.2)ᴴ * O₂)) /
    Matrix.trace (O₁ * O₂)

private def site (x y : ℂ) (a b : ZMod 2) : ℂ := if a ≠ 0 ∨ b ≠ 0 then y else x

private lemma prod_site {n : ℕ} (x y : ℂ) (a b : Bits n) :
    ∏ i, site x y (a i) (b i) = x ^ (n - pauliWeight a b) * y ^ pauliWeight a b := by
  classical
  let s := Finset.univ (α := Fin n)
  let p := fun i : Fin n => a i ≠ 0 ∨ b i ≠ 0
  have hc := s.card_filter_add_card_filter_not p
  have hn : s.card = n := Finset.card_fin n
  change (∏ i ∈ s, if p i then y else x) = x ^ (n - (s.filter p).card) * y ^ (s.filter p).card
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  congr 2
  omega

private lemma sum_bit (f : ZMod 2 → ℂ) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f

private lemma site_transform (x y : ℂ) (u v : ZMod 2) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, site x y a b * CSS.sign (b * u + v * a) =
      site (x + 3 * y) (x - y) u v := by
  have cases_bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases cases_bit u with rfl | rfl <;> rcases cases_bit v with rfl | rfl <;>
    simp [sum_bit, site, CSS.sign_add, CSS.sign_zero, CSS.sign_one] <;> ring

private lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    CSS.sign (∑ i ∈ s, f i) = ∏ i ∈ s, CSS.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CSS.sign_zero]
  | insert i s hi ih => simp [hi, CSS.sign_add, ih]

private def charSign {n : ℕ} (e p : Labels n) : ℂ :=
  CSS.sign (e.2 ⬝ᵥ p.1 + p.2 ⬝ᵥ e.1)

private lemma charSign_prod {n : ℕ} (a b u v : Bits n) :
    charSign (a, b) (u, v) = ∏ i, CSS.sign (b i * u i + v i * a i) := by
  unfold charSign dotProduct
  rw [← Finset.sum_add_distrib, sign_sum]

private abbrev monomial {n : ℕ} (x y : ℂ) (p : Labels n) :=
  x ^ (n - pauliWeight p.1 p.2) * y ^ pauliWeight p.1 p.2

private lemma weight_transform {n : ℕ} (x y : ℂ) (p : Labels n) :
    ∑ e : Labels n, monomial x y e * charSign e p = monomial (x + 3 * y) (x - y) p := by
  obtain ⟨u, v⟩ := p
  rw [Fintype.sum_prod_type]
  simp only [monomial, ← prod_site, charSign_prod, ← Finset.prod_mul_distrib]
  let f (i : Fin n) (a b : ZMod 2) := site x y a b * CSS.sign (b * u i + v i * a)
  calc
    _ = ∑ a : Bits n, ∏ i, ∑ b : ZMod 2, f i (a i) b := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Fintype.prod_sum (fun i b => f i (a i) b)).symm
    _ = ∏ i, ∑ a : ZMod 2, ∑ b : ZMod 2, f i a b :=
      (Fintype.prod_sum (fun i a => ∑ b, f i a b)).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => site_transform x y (u i) (v i))

private noncomputable abbrev sigma {n : ℕ} (p : Labels n) := hermPauli p.1 p.2

private lemma conjugate_basis {n : ℕ} (e p : Labels n) :
    sigma e * sigma p * (sigma e)ᴴ = charSign e p • sigma p := by
  have hcomm : sigma e * sigma p = charSign e p • (sigma p * sigma e) := by
    unfold sigma hermPauli charSign
    simp only [smul_mul_smul_comm, pauliXZ_mul, smul_smul, CSS.sign_add]
    rw [add_comm p.1 e.1, add_comm p.2 e.2]
    congr 1
    change _ * CSS.sign _ = (CSS.sign _ * CSS.sign _) * (_ * CSS.sign _)
    ring_nf (config := {red := .reducible})
    simp [pow_two, CSS.sign_mul_self]
  rw [hermPauli_isHermitian e.1 e.2, hcomm, Matrix.smul_mul, mul_assoc,
    hermPauli_mul_self e.1 e.2, mul_one]

private lemma trace_conjugate_expand {n : ℕ} (e : Labels n) (O₁ O₂ : Op n) :
    (2 : ℂ) ^ n * Matrix.trace (sigma e * O₁ * (sigma e)ᴴ * O₂) =
      ∑ p : Labels n, charSign e p *
        (Matrix.trace (sigma p * O₁) * Matrix.trace (sigma p * O₂)) := by
  have expand : (∑ p : Labels n, pauliCoeff O₁ p.1 p.2 • sigma p) = O₁ := by
    rw [Fintype.sum_prod_type]
    exact sum_pauliCoeff_smul_hermPauli O₁
  conv_lhs => arg 2; rw [← expand]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    conjugate_basis, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold pauliCoeff
  change (2 : ℂ) ^ n * (_ / (2 : ℂ) ^ n * _) = _
  field_simp

/-- **Quantum MacWilliams identity** (Shor–Laflamme, equations (3)–(6), (14)). If
$\operatorname{Tr} O_1 \ne 0$, $\operatorname{Tr} O_2 \ne 0$ and $\operatorname{Tr}(O_1 O_2) \ne 0$,
then for all $x, y \in \mathbb{C}$
$$2^n \operatorname{Tr}(O_1 O_2) \, B(x,y) = \operatorname{Tr} O_1 \operatorname{Tr} O_2 \,
A(x+3y, x-y),$$
where $A$ and $B$ are `shorLaflammeA` and `shorLaflammeB` of $O_1$ and $O_2$: the homogeneous
substitution is $(x,y) \mapsto (x+3y,x-y)$. No restriction on $x+3y$ is required. -/
public theorem quantumMacWilliams {n : ℕ} (O₁ O₂ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (h₁ : Matrix.trace O₁ ≠ 0) (h₂ : Matrix.trace O₂ ≠ 0) (h₁₂ : Matrix.trace (O₁ * O₂) ≠ 0)
    (x y : ℂ) :
    2 ^ n * Matrix.trace (O₁ * O₂) * shorLaflammeB O₁ O₂ x y =
      Matrix.trace O₁ * Matrix.trace O₂ * shorLaflammeA O₁ O₂ (x + 3 * y) (x - y) := by
  let t (p : Labels n) := Matrix.trace (sigma p * O₁) * Matrix.trace (sigma p * O₂)
  have hadj (p : Labels n) : (sigma p)ᴴ = sigma p := hermPauli_isHermitian p.1 p.2
  have cancel (c s : ℂ) (hc : c ≠ 0) : c * (s / c) = s := by field_simp
  unfold shorLaflammeB shorLaflammeA
  rw [mul_assoc, cancel _ _ h₁₂, cancel _ _ (mul_ne_zero h₁ h₂)]
  calc
    _ = ∑ e : Labels n, monomial x y e *
        (2 ^ n * Matrix.trace (sigma e * O₁ * (sigma e)ᴴ * O₂)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
    _ = ∑ e : Labels n, ∑ p : Labels n, monomial x y e * charSign e p * t p := by
      apply Finset.sum_congr rfl
      intro e _
      rw [trace_conjugate_expand, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => (mul_assoc _ _ (t p)).symm)
    _ = ∑ p : Labels n, (∑ e : Labels n, monomial x y e * charSign e p) * t p := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [weight_transform]
      change _ * t p = _ * (_ * Matrix.trace ((sigma p)ᴴ * O₂))
      rw [hadj]

end Cslib.CodingTheory.QuantumCode
