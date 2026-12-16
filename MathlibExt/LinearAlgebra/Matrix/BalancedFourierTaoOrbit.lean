/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Balanced column characters in order six

A zero-sum charge eliminates column phases, but row phases rotate its coefficient. For
three positive and three negative exponents, compare the exact coefficient on the Tao orbit
with cancellation for orthogonal columns whose ratios take two opposite values.
-/

public section

namespace Matrix

open Finset

private abbrev I₆ := Fin 6

/-- **Normalized column Fourier coefficient in order six.**
For a complex $6\times6$ matrix $H$ and integer charge $q$, the coefficient $g_H(q)$ is
one sixth of the sum, over columns $j$, of $\prod_i H_{ij}^{q_i}$. On unit-modulus entries
negative powers are powers of the reciprocal.

Source: M. Matolcsi, I. Z. Ruzsa and M. Weiner, *Systems of mutually unbiased Hadamard matrices
containing real and complex matrices*, Australasian Journal of Combinatorics 55 (2013), 35–47,
§2, (1), p. 38 (https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p035.pdf), for the unnormalized
column sum on unit entries. Dividing by six is our normalization. Extending the definition to
arbitrary complex matrices, with the inverse of zero taken as zero, is done here. -/
@[expose] noncomputable def columnFourierSix (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Fin 6 → ℤ) : ℂ :=
  (∑ j, ∏ i, H i j ^ q i) / 6

private lemma powers_const (s : Finset I₆) (q : I₆ → ℤ) {z : ℂ} (hz : z ≠ 0) :
    ∏ i ∈ s, z ^ q i = z ^ (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ hz]

/-- **Transport of balanced Fourier coefficients under permutations and phases.**
For $\sum_i q_i=0$, replace $H_{ij}$ by $u_i v_j H_{\rho(i),\tau(j)}$, where $u_i,v_j$ are
unit phases and $\rho,\tau$ are permutations. The normalized coefficient becomes
$\bigl(\prod_i u_i^{q_i}\bigr)g_H(q\circ\rho^{-1})$. In particular column phases and column
order do not affect it, and after transporting the charge its modulus is unchanged.

Source: M. Matolcsi, I. Z. Ruzsa and M. Weiner, *Systems of mutually unbiased Hadamard matrices
containing real and complex matrices*, Australasian Journal of Combinatorics 55 (2013), 35–47,
§2, (1), p. 38 (https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p035.pdf), for the unnormalized
character sum. The balanced transport law is derived here. -/
theorem columnFourierSix_transport (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Fin 6 → ℤ)
    (hq : ∑ i, q i = 0) (ρ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    let K := of fun i j ↦ u i * v j * H (ρ i) (τ j)
    columnFourierSix K q = (∏ i, u i ^ q i) * columnFourierSix H (q ∘ ρ.symm) ∧
      ‖columnFourierSix K q‖ = ‖columnFourierSix H (q ∘ ρ.symm)‖ := by
  dsimp only
  have he (j : I₆) : (∏ i, (u i * v j * H (ρ i) (τ j)) ^ q i) =
      (∏ i, u i ^ q i) * ∏ i, H i (τ j) ^ q (ρ.symm i) := by
    have nz : v j ≠ 0 := fun e ↦ by have h := hv j; simp [e] at h
    simp only [mul_zpow, prod_mul_distrib, powers_const univ q nz, hq, zpow_zero, mul_one]
    congr 1
    simpa using Equiv.prod_comp ρ (fun i ↦ H i (τ j) ^ q (ρ.symm i))
  have main : columnFourierSix (of fun i j ↦ u i * v j * H (ρ i) (τ j)) q =
      (∏ i, u i ^ q i) * columnFourierSix H (q ∘ ρ.symm) := by
    simp only [columnFourierSix, of_apply, he, ← mul_sum, Function.comp_apply]
    rw [show (∑ j, ∏ i, H i (τ j) ^ q (ρ.symm i)) = ∑ j, ∏ i, H i j ^ q (ρ.symm i) from
      Equiv.sum_comp τ (fun j ↦ ∏ i, H i j ^ q (ρ.symm i))]; ring
  refine ⟨main, ?_⟩
  rw [main, norm_mul, norm_prod]; simp [hu]

private abbrev charge (S : Finset I₆) (i : I₆) : ℤ := if i ∈ S then 1 else -1

private lemma balanced_sum (S : Finset I₆) (hS : S.card = 3) : ∑ i, charge S i = 0 := by
  exact (show ∀ s : Finset I₆, s.card = 3 → ∑ i, charge s i = 0 by decide) S hS

-- This is a local notation for the published table in the page's ordering, not a
-- second publicly named Tao matrix. The orbit statement also applies to matrices given
-- under another name by supplying their entry equations.
local notation "taoExp" =>
  (!![0,0,0,0,0,0; 0,0,1,2,2,1; 0,1,0,1,2,2; 0,2,1,0,1,2; 0,2,2,1,0,1; 0,1,2,2,1,0] :
    Matrix (Fin 6) (Fin 6) (Fin 3))
private abbrev residue (S : Finset I₆) (j : I₆) := ∑ i, if i ∈ S then taoExp i j else -taoExp i j
private abbrev bin (S : Finset I₆) : Fin 3 := if ∃ j, residue S j = 1 then 1 else 2
private noncomputable abbrev ω := Complex.exp (2 * Real.pi * Complex.I / 3)
private noncomputable abbrev ph (k : Fin 3) := ω ^ k.val
private noncomputable abbrev T : Matrix I₆ I₆ ℂ := fun i j ↦ ph (taoExp i j)

private lemma ph_add (a b : Fin 3) : ph (a + b) = ph a * ph b := by
  have h : ω^3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  change ω ^ ((a.val + b.val) % 3) = _; rw [← pow_eq_pow_mod _ h, pow_add]

private lemma ph_sum (s : Finset I₆) (a : I₆ → Fin 3) : ph (∑ i ∈ s, a i) = ∏ i ∈ s, ph (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [ph]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ph_add, ih]

private lemma base_value (S : Finset I₆) (hS : S.card = 3) :
    columnFourierSix T (charge S) = (1 + ph (bin S)) / 2 ∧
      ‖columnFourierSix T (charge S)‖ = 1 / 2 := by
  have neg (k : Fin 3) : ph (-k) = (ph k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← ph_add, neg_add_cancel]; rfl
  have entry (j : I₆) : (∏ i, T i j ^ charge S i) = ph (residue S j) := by
    rw [ph_sum]; apply prod_congr rfl; intro i _; by_cases hi : i ∈ S <;> simp [T, charge, hi, neg]
  -- Only three columns in residue zero and three in one nonzero residue occur.
  have hist : ∀ s : Finset I₆, s.card = 3 → ∀ t : Fin 3,
      (univ.filter (fun j ↦ residue s j = t)).card =
        (if t = 0 then 3 else 0) + (if t = bin s then 3 else 0) := by decide
  have sum : (∑ j, ph (residue S j)) =
      ∑ t, ((univ.filter (fun j ↦ residue S j = t)).card : ℂ) * ph t := by
    simpa only [sum_const, nsmul_eq_mul] using (sum_fiberwise' univ (residue S) ph).symm
  have hb : bin S = 1 ∨ bin S = 2 := by dsimp only [bin]; split <;> simp
  have val : columnFourierSix T (charge S) = (1 + ph (bin S)) / 2 := by
    simp only [columnFourierSix, entry, sum, hist S hS, Fin.sum_univ_three]
    rcases hb with e | e <;> rw [e] <;> norm_num [ph] <;> ring
  have hgeom := (Complex.isPrimitiveRoot_exp 3 (by decide)).geom_sum_eq_zero (by decide)
  have hw : 1 + ω + ω^2 = 0 := by simpa [sum_range_succ, ω] using hgeom
  have hn : ‖ω‖ = 1 := by simp [ω, Complex.norm_exp]
  refine ⟨val, ?_⟩; rw [val, norm_div]; rcases hb with e | e <;> rw [e]
  · change ‖1 + ω^1‖ / ‖(2 : ℂ)‖ = _
    rw [pow_one, show 1 + ω = -(ω^2) by linear_combination hw]; simp [hn]
  · change ‖1 + ω^2‖ / ‖(2 : ℂ)‖ = _
    rw [show 1 + ω^2 = -ω by linear_combination hw]; simp [hn]

/-- **Balanced Fourier coefficients on the phased and permuted Tao orbit.**
Let $T$ be Tao's cubic matrix with exponent rows $000000,001221,010122,021012,022101,012210$
for $\omega=\exp(2\pi i/3)$. Suppose $H_{ij}=u_i v_j T_{\rho(i),\tau(j)}$ with arbitrary unit
phases and row and column permutations. Choose any three-element set $S$ of positive rows;
the charge $q$ is $+1$ on $S$ and $-1$ elsewhere. For the positive rows $\rho(S)$ in $T$,
let $b=1$ if any signed column exponent is $1$ modulo three, and $b=2$ otherwise. Then
$g_H(q)=(\prod_i u_i^{q_i})(1+\omega^b)/2$, and $|g_H(q)|=1/2$.

Source: M. Matolcsi, I. Z. Ruzsa and M. Weiner, *Systems of mutually unbiased Hadamard matrices
containing real and complex matrices*, Australasian Journal of Combinatorics 55 (2013), 35–47,
§2, (1) and Conjecture 2.3, pp. 38, 42 (https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p035.pdf),
for the character sum, charges, and exceptional class, not the evaluation.

Source: T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical
Research Letters 11 (2004), 251–258, §2, pp. 3–4 of arXiv:math/0306134v2
(https://arxiv.org/pdf/math/0306134v2), for the representative up to a simultaneous permutation.
The exact values throughout its orbit are derived here. -/
theorem columnFourierSix_tao_orbit (H : Matrix (Fin 6) (Fin 6) ℂ)
    (ρ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (S : Finset (Fin 6)) (hS : S.card = 3) :
    let E := taoExp
    let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let q := fun i ↦ if i ∈ S then (1 : ℤ) else -1
    let P := S.map ρ.toEmbedding
    let r := fun j ↦ ∑ i, if i ∈ P then E i j else -E i j
    let b : Fin 3 := if ∃ j, r j = 1 then 1 else 2
    (∀ i j, H i j = u i * v j * ζ ^ (E (ρ i) (τ j)).val) →
      columnFourierSix H q = (∏ i, u i ^ q i) * ((1 + ζ ^ b.val) / 2) ∧
        ‖columnFourierSix H q‖ = 1 / 2 := by
  dsimp only; intro h
  let P := S.map ρ.toEmbedding
  have eqQ : charge S ∘ ρ.symm = charge P := by funext i; simp [charge, P]
  have ht := columnFourierSix_transport T (charge S) (balanced_sum S hS) ρ τ u v hu hv
  have he : of (fun i j ↦ u i * v j * T (ρ i) (τ j)) = H := by ext i j; exact (h i j).symm
  dsimp only at ht; rw [he, eqQ] at ht
  have b := base_value P (by simpa [P] using hS)
  exact ⟨ht.1.trans (congrArg (_ * ·) b.1), ht.2.trans b.2⟩

private abbrev signAt (P : Finset I₆) (i : I₆) : ℂ := if i ∈ P then -1 else 1

private lemma sign_sum (P : Finset I₆) : ∑ i, signAt P i = 6 - 2 * (P.card : ℂ) := by
  have he (i : I₆) : signAt P i = 1 - 2 * (if i ∈ P then 1 else 0 : ℂ) := by
    by_cases h : i ∈ P <;> norm_num [signAt, h]
  simp [he, sum_sub_distrib, mul_comm]

/-- **Fourier vanishing from proportional squared columns in order six.**
Let $H$ be an order-six complex Hadamard matrix. Suppose there is a fixed-point-free
permutation $p$ of its columns such that for every $j$ the entrywise squares of columns
$p(j)$ and $j$ are proportional. Then $g_H(q)=0$ for every charge with three $+1$ and
three $-1$ entries. The proportionality constant may depend on the column.

Source: M. Matolcsi, I. Z. Ruzsa and M. Weiner, *Systems of mutually unbiased Hadamard matrices
containing real and complex matrices*, Australasian Journal of Combinatorics 55 (2013), 35–47,
§2, (1) and Conjecture 2.3, pp. 38, 42 (https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p035.pdf),
for the character sum and the vanishing problem. This sufficient condition is derived here. -/
theorem IsHadamard.columnFourierSix_eq_zero_of_proportional_squares
    {H : Matrix (Fin 6) (Fin 6) ℂ} (hh : H.IsHadamard) (p : Equiv.Perm (Fin 6))
    (hp : ∀ j, p j ≠ j) (hsq : ∀ j, ∃ c : ℂ, ∀ i, H i (p j) ^ 2 = c * H i j ^ 2)
    (S : Finset (Fin 6)) (hS : S.card = 3) :
    columnFourierSix H (fun i ↦ if i ∈ S then (1 : ℤ) else -1) = 0 := by
  let m (j : I₆) := ∏ i, H i j ^ charge S i
  have unit (i j : I₆) := (Unitary.mem_iff.mp (hh.apply_mem i j)).1
  have nz (i j : I₆) : H i j ≠ 0 := fun e ↦ by have h := unit i j; simp [e] at h
  have opposite (j : I₆) : m (p j) = -m j := by
    obtain ⟨c, hc⟩ := hsq j
    let z := H 0 (p j) / H 0 j
    have hz : z ≠ 0 := div_ne_zero (nz _ _) (nz _ _)
    have hz2 : z ^ 2 = c := by
      change (H 0 (p j) / H 0 j) ^ 2 = c
      rw [div_pow, hc, mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ _))]
    let P := univ.filter fun i ↦ H i (p j) ≠ z * H i j
    have he (i : I₆) : H i (p j) = signAt P i * z * H i j := by
      have hs : H i (p j) = z * H i j ∨ H i (p j) = -(z * H i j) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [mul_pow, hz2, hc])
      rcases hs with h | h
      · simp [P, signAt, h]
      · have hn : -(z * H i j) ≠ z * H i j := by
          intro h'; apply mul_ne_zero hz (nz i j); linear_combination -h' / 2
        simp [P, signAt, h, hn]
    have dot : (∑ i, star (H i j) * H i (p j)) = 0 := by
      have h := congrArg (fun M : Matrix I₆ I₆ ℂ ↦ M j (p j)) hh.conjTranspose_mul
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        one_apply_ne (Ne.symm (hp j)), smul_zero] using h
    have prod (i : I₆) : star (H i j) * H i (p j) = z * signAt P i := by
      rw [he, ← one_mul (z * signAt P i), ← unit i j]; ring
    simp_rw [prod] at dot
    rw [← mul_sum, sign_sum] at dot
    have hP : P.card = 3 := by
      have e := (mul_eq_zero.mp dot).resolve_left hz
      have h3 : (P.card : ℂ) = 3 := by linear_combination -e / 2
      exact_mod_cast h3
    have sg (i : I₆) : signAt P i ^ charge S i = signAt P i := by
      by_cases a : i ∈ S <;> by_cases b : i ∈ P <;> simp [signAt, charge, a, b]
    have sgprod : (∏ i, signAt P i) = -1 := by norm_num [signAt, hP]
    dsimp only [m]; simp only [he, mul_zpow, prod_mul_distrib, sg, sgprod, powers_const univ _ hz,
      balanced_sum S hS, zpow_zero, mul_one, neg_one_mul]
  have e := Equiv.sum_comp p m
  simp_rw [opposite] at e
  rw [sum_neg_distrib] at e
  change (∑ j, m j) / 6 = 0
  have z : ∑ j, m j = 0 := by linear_combination -e / 2
  rw [z, zero_div]

end Matrix
