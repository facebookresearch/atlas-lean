/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperatorLevelN
public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomialReps
import Mathlib.Algebra.Field.ZMod

/-!
# Shimura's `T_p` for `Γ₀(N)` agrees with main's `heckeTLin`

For a prime `p` not dividing `N`:

* `CongruenceSubgroup.mem_doubleCoset_diag_iff`: the double coset `Γ₀(N) diag(1, p) Γ₀(N)` of
  integral matrices consists of the matrices of determinant `p` with lower left entry divisible by
  `N`;
* `CuspForm.doubleCoset_diag_eq_iUnion`, `CuspForm.heckeCosetReps_disjoint`: in `GL₂(ℝ)` it is the
  disjoint union of the `p + 1` right cosets `Γ₀(N) diag(p, 1)` and `Γ₀(N) !![1, j; 0, p]`,
  `0 ≤ j < p`, with the representatives of `WLight.modularPolynomialReps_prime`;
* `CuspForm.doubleCosetMap_diag_eq_heckeTLin`: hence `[Γ₀(N) diag(1, p) Γ₀(N)]_k` is main's
  `CuspForm.heckeTLin`;
* `CuspForm.heckeT_Gamma0_eq_heckeTLin`: the operator `T_p` of `CuspForm.heckeT` for `Γ₀(N)` is
  main's `CuspForm.heckeTLin`.

All the operators are in Mathlib's normalization of the slash action, with the factor `det(α)^(k-1)`
for `det α > 0`; Shimura's slash has `det(α)^(k/2)`, so the equalities recover Shimura's operators
at weight `k = 2`, the weight in which he defines `T_q`. The statements about a general group take
`Γ₁(N) ≤ Γ`; Shimura assumes `Γ₁(N) ≤ Γ ≤ Γ₀(N)`.

Also `CuspForm.heckeT_one` (`T_1` is the identity) and the definition
`CuspForm.IsNormalizedCommonEigenfunction`.

## References

* G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544: §1, pp. 525–526.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Pointwise ModularForm MatrixGroups

namespace CongruenceSubgroup

variable {N p : ℕ}

/-- If $N$ divides the lower left entry of an integral matrix $\beta$, it divides the lower left
entry of $\gamma_1 \beta \gamma_2$ for $\gamma_1, \gamma_2 \in \Gamma_0(N)$. -/
theorem dvd_mul_mul_one_zero {γ₁ γ₂ : SL(2, ℤ)} (h₁ : γ₁ ∈ Gamma0 N) (h₂ : γ₂ ∈ Gamma0 N)
    {β : Matrix (Fin 2) (Fin 2) ℤ} (hβ : (N : ℤ) ∣ β 1 0) :
    (N : ℤ) ∣ ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * β * γ₂) 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h₁ h₂
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left h₁ _)
    (dvd_mul_of_dvd_right hβ _)) _) (dvd_mul_of_dvd_right h₂ _)

/-- **Right cosets of $\Gamma_0(N)$ in the integral matrices of determinant $p$.** Let $p$ be a
prime not dividing $N$ and $\beta$ an integral matrix with $\det \beta = p$ and lower left entry
divisible by $N$. Then $\beta = \gamma r$ with $\gamma \in \Gamma_0(N)$ and $r$ one of the $p + 1$
matrices $\begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}$,
$\begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}$ ($0 \le j < p$) of `WLight.modularPolynomialReps p`
(`WLight.modularPolynomialReps_prime`). -/
theorem exists_mem_Gamma0_mul_eq (hp : p.Prime) (hpN : ¬ p ∣ N)
    (β : Matrix (Fin 2) (Fin 2) ℤ) (hdet : β.det = p) (hc : (N : ℤ) ∣ β 1 0) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ ∃ r ∈ WLight.modularPolynomialReps p,
      β = (γ : Matrix (Fin 2) (Fin 2) ℤ) * r := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcop : IsCoprime (p : ℤ) N :=
    Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  rw [Matrix.det_fin_two] at hdet
  set a := β 0 0
  set b := β 0 1
  set c := β 1 0
  set d := β 1 1
  have hβ : β = !![a, b; c, d] := Matrix.eta_fin_two β
  have hdetZ : (a : ZMod p) * d - b * c = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hdet
    push_cast at this
    rw [this, ZMod.natCast_self]
  by_cases hac : (a : ZMod p) = 0 ∧ (c : ZMod p) = 0
  · obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 hac.1
    obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 hac.2
    have hdet' : a' * d - b * c' = 1 := by
      have h : (p : ℤ) * (a' * d - b * c') = p * 1 := by
        rw [ha', hc'] at hdet
        linear_combination hdet
      exact mul_left_cancel₀ hp0 h
    let γ : SL(2, ℤ) := ⟨!![a', b; c', d], by rw [Matrix.det_fin_two_of]; exact hdet'⟩
    refine ⟨γ, ?_, !![(p : ℤ), 0; 0, 1], ?_, ?_⟩
    · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h : (N : ℤ) ∣ c' := hcop.symm.dvd_of_dvd_mul_left (hc' ▸ hc)
      simpa [γ] using h
    · rw [WLight.modularPolynomialReps_prime hp]
      exact Finset.mem_insert_self _ _
    · rw [hβ, ha', hc']
      simp only [γ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · obtain ⟨j, hjp, hbj, hdj⟩ : ∃ j : ℕ, j < p ∧ (b : ZMod p) = a * j ∧ (d : ZMod p) = c * j := by
      by_cases ha : (a : ZMod p) = 0
      · have hc0 : (c : ZMod p) ≠ 0 := fun h => hac ⟨ha, h⟩
        refine ⟨((d : ZMod p) / (c : ZMod p)).val, ZMod.val_lt _, ?_, ?_⟩
        · rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdetZ
          rw [ha, zero_mul]
          exact hdetZ.resolve_right hc0
        · rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hc0]
      · refine ⟨((b : ZMod p) / (a : ZMod p)).val, ZMod.val_lt _, ?_, ?_⟩
        · rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ ha]
        · rw [ZMod.natCast_zmod_val]
          apply mul_left_cancel₀ ha
          rw [sub_eq_zero] at hdetZ
          rw [hdetZ]
          field_simp
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (b - a * j) p).1 (by
      push_cast; rw [hbj, sub_self])
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - c * j) p).1 (by
      push_cast; rw [hdj, sub_self])
    have hdet' : a * v - u * c = 1 := by
      have h : (p : ℤ) * (a * v - u * c) = p * 1 := by
        linear_combination (-a) * hv + c * hu + hdet
      exact mul_left_cancel₀ hp0 h
    let γ : SL(2, ℤ) := ⟨!![a, u; c, v], by rw [Matrix.det_fin_two_of]; exact hdet'⟩
    refine ⟨γ, ?_, !![1, (j : ℤ); 0, (p : ℤ)], ?_, ?_⟩
    · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [γ] using hc
    · rw [WLight.modularPolynomialReps_prime hp]
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjp, rfl⟩)
    · rw [hβ]
      simp only [γ]
      ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hu
      · linear_combination hv

/-- A subgroup $\Gamma$ of $\mathrm{SL}_2(\mathbb{Z})$ as a set of integral matrices. -/
abbrev intSet (Γ : Subgroup SL(2, ℤ)) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) '' (Γ : Set _)

/-- Let $\beta$ be an integral matrix whose lower left entry is divisible by $N$. Then every element
of the double coset $\Gamma_0(N) \beta \Gamma_0(N)$ of integral matrices has the determinant of
$\beta$ and lower left entry divisible by $N$. -/
theorem det_and_dvd_of_mem_doubleCoset {β y : Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : (N : ℤ) ∣ β 1 0)
    (hy : y ∈ intSet (Gamma0 N) * {β} * intSet (Gamma0 N)) :
    y.det = β.det ∧ (N : ℤ) ∣ y 1 0 := by
  obtain ⟨_, ⟨_, ⟨γ₁, h₁, rfl⟩, _, rfl, rfl⟩, _, ⟨γ₂, h₂, rfl⟩, rfl⟩ := hy
  refine ⟨?_, dvd_mul_mul_one_zero h₁ h₂ hβ⟩
  beta_reduce
  have e₁ : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ₁.2
  have e₂ : (γ₂ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ₂.2
  rw [det_mul, det_mul, e₁, e₂, one_mul, mul_one]

/-- Left multiplication by $\gamma \in \Gamma_0(N)$ preserves the double coset
$\Gamma_0(N) \beta \Gamma_0(N)$ of integral matrices. -/
theorem mem_intSet_mul_mul {β : Matrix (Fin 2) (Fin 2) ℤ} {γ γ₁ γ₂ : SL(2, ℤ)}
    (h : γ ∈ Gamma0 N) (h₁ : γ₁ ∈ Gamma0 N) (h₂ : γ₂ ∈ Gamma0 N) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * (γ₁ * β * γ₂) ∈
      intSet (Gamma0 N) * {β} * intSet (Gamma0 N) := by
  refine ⟨_, ⟨_, ⟨γ * γ₁, (Gamma0 N).mul_mem h h₁, rfl⟩, β, rfl, rfl⟩, _, ⟨γ₂, h₂, rfl⟩, ?_⟩
  change (γ : Matrix (Fin 2) (Fin 2) ℤ) * γ₁ * β * γ₂ = _
  simp only [Matrix.mul_assoc]

/-- The $p + 1$ matrices of `WLight.modularPolynomialReps p` lie in the double coset
$\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$, for a prime $p$ not dividing
$N$. -/
theorem mem_doubleCoset_diag_of_mem_reps (hp : p.Prime) (hpN : ¬ p ∣ N)
    {r : Matrix (Fin 2) (Fin 2) ℤ} (hr : r ∈ WLight.modularPolynomialReps p) :
    r ∈ intSet (Gamma0 N) * {!![1, 0; 0, (p : ℤ)]} * intSet (Gamma0 N) := by
  rw [WLight.modularPolynomialReps_prime hp, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr with rfl | ⟨j, -, rfl⟩
  · have hcop : IsCoprime (p : ℤ) N :=
      Int.isCoprime_iff_gcd_eq_one.2 (by
        rw [Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    obtain ⟨u, v, huv⟩ := hcop
    let γ₁ : SL(2, ℤ) := ⟨!![(p : ℤ), -v; (N : ℤ), u], by
      rw [Matrix.det_fin_two_of]; linear_combination huv⟩
    let γ₂ : SL(2, ℤ) := ⟨!![u * p, v; -(N : ℤ), 1], by
      rw [Matrix.det_fin_two_of]; linear_combination huv⟩
    have h₁ : γ₁ ∈ Gamma0 N := by
      rw [Gamma0_mem]; simp [γ₁]
    have h₂ : γ₂ ∈ Gamma0 N := by
      rw [Gamma0_mem]; simp [γ₂]
    refine ⟨_, ⟨_, ⟨γ₁, h₁, rfl⟩, _, rfl, rfl⟩, _, ⟨γ₂, h₂, rfl⟩, ?_⟩
    simp only [γ₁, γ₂]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.zero_eta,
        Fin.mk_one] <;>
      first | ring1 | linear_combination (p : ℤ) * huv | linear_combination huv
  · let T : SL(2, ℤ) := ⟨!![1, (j : ℤ); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    have hT : T ∈ Gamma0 N := by
      rw [Gamma0_mem]; simp [T]
    refine ⟨_, ⟨_, ⟨1, (Gamma0 N).one_mem, rfl⟩, _, rfl, rfl⟩, _, ⟨T, hT, rfl⟩, ?_⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) * _ * _ = _
    simp only [T, Matrix.one_mul]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The double coset $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$.** For
a prime $p$ not dividing $N$, an integral matrix lies in
$\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$ if and only if its
determinant is $p$ and its lower left entry is divisible by $N$. -/
theorem mem_doubleCoset_diag_iff (hp : p.Prime) (hpN : ¬ p ∣ N) (y : Matrix (Fin 2) (Fin 2) ℤ) :
    y ∈ intSet (Gamma0 N) * {!![1, 0; 0, (p : ℤ)]} * intSet (Gamma0 N) ↔
      y.det = p ∧ (N : ℤ) ∣ y 1 0 := by
  constructor
  · intro hy
    have := det_and_dvd_of_mem_doubleCoset (β := !![1, 0; 0, (p : ℤ)]) (by simp) hy
    simpa [Matrix.det_fin_two_of] using this
  · rintro ⟨hdet, hc⟩
    obtain ⟨γ, hγ, r, hr, rfl⟩ := exists_mem_Gamma0_mul_eq hp hpN y hdet hc
    obtain ⟨_, ⟨_, ⟨γ₁, h₁, rfl⟩, _, rfl, rfl⟩, _, ⟨γ₂, h₂, rfl⟩, hrr⟩ :=
      mem_doubleCoset_diag_of_mem_reps hp hpN hr
    rw [← hrr]
    exact mem_intSet_mul_mul hγ h₁ h₂

/-- Membership in a double coset $\Gamma \beta \Gamma$ of integral matrices. -/
theorem mem_intSet_mul_iff (Γ : Subgroup SL(2, ℤ)) (β y : Matrix (Fin 2) (Fin 2) ℤ) :
    y ∈ intSet Γ * {β} * intSet Γ ↔ ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ,
      y = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * β * g₂ := by
  simp only [Set.mul_singleton, Set.mem_mul, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨_, ⟨g₁, hg₁, rfl⟩, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩
    exact ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  · rintro ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    exact ⟨_, ⟨_, ⟨g₁, hg₁, rfl⟩, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩

/-- If $\beta \in \Gamma \alpha \Gamma$, then $\Gamma \beta \Gamma = \Gamma \alpha \Gamma$. -/
theorem doubleCoset_eq_of_mem (Γ : Subgroup SL(2, ℤ)) {α β : Matrix (Fin 2) (Fin 2) ℤ}
    (h : β ∈ intSet Γ * {α} * intSet Γ) :
    intSet Γ * {β} * intSet Γ = intSet Γ * {α} * intSet Γ := by
  obtain ⟨g₁, hg₁, g₂, hg₂, hβ⟩ := (mem_intSet_mul_iff Γ α β).1 h
  have inv₁ : ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * g₁ = 1 :=
    congrArg Subtype.val (inv_mul_cancel g₁)
  have inv₂ :
      (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel g₂)
  ext y
  rw [mem_intSet_mul_iff, mem_intSet_mul_iff]
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    refine ⟨h₁ * g₁, Γ.mul_mem hh₁ hg₁, g₂ * h₂, Γ.mul_mem hg₂ hh₂, ?_⟩
    change (h₁ : Matrix (Fin 2) (Fin 2) ℤ) * β * h₂ = h₁ * g₁ * α * (g₂ * h₂)
    rw [hβ]
    simp only [Matrix.mul_assoc]
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    refine ⟨h₁ * g₁⁻¹, Γ.mul_mem hh₁ (Γ.inv_mem hg₁), g₂⁻¹ * h₂, Γ.mul_mem (Γ.inv_mem hg₂) hh₂, ?_⟩
    change (h₁ : Matrix (Fin 2) (Fin 2) ℤ) * α * h₂ =
      h₁ * ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * β *
      (((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * h₂)
    rw [hβ]
    calc (h₁ : Matrix (Fin 2) (Fin 2) ℤ) * α * h₂
        = h₁ * ((((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * g₁) * α *
            ((g₂ : Matrix (Fin 2) (Fin 2) ℤ) * ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) *
          h₂ := by rw [inv₁, inv₂, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

end CongruenceSubgroup

namespace CuspForm

open CongruenceSubgroup

variable {N p : ℕ} {k : ℤ}

/- `Matrix.SpecialLinearGroup.mapGL_coe_matrix` at `ℤ → ℝ`, with the cast written as `Int.cast`. -/
private theorem coe_mapGL (γ : SL(2, ℤ)) :
    ((SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) := by
  rw [SpecialLinearGroup.mapGL_coe_matrix]
  rfl

/- `ModularForm.val_heckeUpperMatrix`, with the entries cast from integers. -/
private theorem val_heckeUpperMatrix_eq_map {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    ((heckeUpperMatrix p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, (j : ℤ); 0, (p : ℤ)]).map (Int.cast : ℤ → ℝ) := by
  rw [val_heckeUpperMatrix hp]
  ext i l
  fin_cases i <;> fin_cases l <;> simp

/- `ModularForm.val_heckeDiagMatrix`, with the entries cast from integers. -/
private theorem val_heckeDiagMatrix_eq_map {p : ℕ} (hp : p ≠ 0) :
    ((heckeDiagMatrix p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![(p : ℤ), 0; 0, 1]).map (Int.cast : ℤ → ℝ) := by
  rw [val_heckeDiagMatrix hp]
  ext i l
  fin_cases i <;> fin_cases l <;> simp

/-- The finite set of `heckeDiagMatrix p` and the `heckeUpperMatrix p j`, $0 \le j < p$, in
$\mathrm{GL}_2(\mathbb{R})$. For $p \ne 0$ these are the matrices
$\begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}$.
For a prime $p$, the sum of main's `ModularForm.heckeT k p` is a sum over this set, a separate
theorem (`CuspForm.sum_heckeCosetReps`). That the set then has $p + 1$ elements is also a separate
fact, not proved by this definition: the upper-right entry distinguishes the $p$ upper matrices,
and the upper-left entry distinguishes the diagonal one, as $p > 1$. -/
noncomputable def heckeCosetReps (p : ℕ) : Finset (GL (Fin 2) ℝ) :=
  insert (heckeDiagMatrix p) ((Finset.range p).image (heckeUpperMatrix p))

/-- For a prime $p$, each element of `heckeCosetReps p` is the image of an element of
`WLight.modularPolynomialReps p`. -/
theorem exists_rep_of_mem_heckeCosetReps (hp : p.Prime) {a : GL (Fin 2) ℝ}
    (ha : a ∈ heckeCosetReps p) :
    ∃ r ∈ WLight.modularPolynomialReps p, (a : Matrix (Fin 2) (Fin 2) ℝ) = r.map Int.cast := by
  rw [WLight.modularPolynomialReps_prime hp]
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact ⟨_, Finset.mem_insert_self _ _, val_heckeDiagMatrix_eq_map hp.ne_zero⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩),
      val_heckeUpperMatrix_eq_map hp.ne_zero j⟩

/-- For a prime $p$, each element of `WLight.modularPolynomialReps p` has its image in
`heckeCosetReps p`. -/
theorem exists_mem_heckeCosetReps (hp : p.Prime) {r : Matrix (Fin 2) (Fin 2) ℤ}
    (hr : r ∈ WLight.modularPolynomialReps p) :
    ∃ a ∈ heckeCosetReps p, (a : Matrix (Fin 2) (Fin 2) ℝ) = r.map Int.cast := by
  rw [WLight.modularPolynomialReps_prime hp] at hr
  rcases Finset.mem_insert.1 hr with rfl | hr
  · exact ⟨_, Finset.mem_insert_self _ _, val_heckeDiagMatrix_eq_map hp.ne_zero⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩),
      val_heckeUpperMatrix_eq_map hp.ne_zero j⟩

/-- $\det \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \neq 0$ for a prime $p$. -/
theorem det_diag_ne_zero (hp : p.Prime) : (!![1, 0; 0, (p : ℤ)]).det ≠ 0 := by
  rw [Matrix.det_fin_two_of]
  simpa using hp.ne_zero

/-- **The decomposition of $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$
into right cosets.** For a prime $p$ not dividing $N$, in $\mathrm{GL}_2(\mathbb{R})$,

$$\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N) = \Gamma_0(N)
\begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix} \cup
\bigcup_{j = 0}^{p - 1} \Gamma_0(N) \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix},$$

a disjoint union (`heckeCosetReps_disjoint`). -/
theorem doubleCoset_diag_eq_iUnion [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) :
    (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL _ (det_diag_ne_zero hp))} *
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) =
      ⋃ a ∈ heckeCosetReps p,
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
          {a} := by
  ext x
  rw [mem_mul_singleton_mul_iff, Set.mem_iUnion₂]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨hdet, hc⟩ := (mem_doubleCoset_diag_iff hp hpN y).1 hy
    obtain ⟨γ, hγ, r, hr, rfl⟩ := exists_mem_Gamma0_mul_eq hp hpN y hdet hc
    obtain ⟨a, ha, har⟩ := exists_mem_heckeCosetReps hp hr
    refine ⟨a, ha, ?_⟩
    rw [Set.mul_singleton, Set.mem_image]
    refine ⟨SpecialLinearGroup.mapGL ℝ γ, Subgroup.mem_map.2 ⟨γ, hγ, rfl⟩, ?_⟩
    apply Units.ext
    rw [Units.val_mul, coe_mapGL, har, hxy]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  · rintro ⟨a, ha, hx⟩
    rw [Set.mul_singleton, Set.mem_image] at hx
    obtain ⟨_, hg, rfl⟩ := hx
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨r, hr, har⟩ := exists_rep_of_mem_heckeCosetReps hp ha
    obtain ⟨_, ⟨_, ⟨γ₁, h₁, rfl⟩, _, rfl, rfl⟩, _, ⟨γ₂, h₂, rfl⟩, hrr⟩ :=
      mem_doubleCoset_diag_of_mem_reps hp hpN hr
    refine ⟨_, mem_intSet_mul_mul hγ h₁ h₂, ?_⟩
    have hrr' : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, (p : ℤ)] * γ₂ = r := hrr
    rw [Units.val_mul, coe_mapGL, har, hrr']
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

/-- For a prime $p$, the right cosets $\Gamma_0(N) a$ indexed by distinct elements $a$ of
`heckeCosetReps p` are disjoint: two of them that meet have the same representative. -/
theorem heckeCosetReps_disjoint (hp : p.Prime) {a a' : GL (Fin 2) ℝ}
    (ha : a ∈ heckeCosetReps p) (ha' : a' ∈ heckeCosetReps p)
    (h : (((((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
      {a}) ∩ ((((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {a'})).Nonempty) :
    a = a' := by
  obtain ⟨r, hr, har⟩ := exists_rep_of_mem_heckeCosetReps hp ha
  obtain ⟨r', hr', har'⟩ := exists_rep_of_mem_heckeCosetReps hp ha'
  obtain ⟨z, hz₁, hz₂⟩ := h
  rw [Set.mul_singleton, Set.mem_image] at hz₁ hz₂
  obtain ⟨_, hg, hz⟩ := hz₁
  obtain ⟨_, hg', hz'⟩ := hz₂
  obtain ⟨γ, -, rfl⟩ := Subgroup.mem_map.1 hg
  obtain ⟨γ', -, rfl⟩ := Subgroup.mem_map.1 hg'
  have hmat : (γ : Matrix (Fin 2) (Fin 2) ℤ) * r = γ' * r' := by
    apply Matrix.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective
    have hz0 : SpecialLinearGroup.mapGL ℝ γ * a = z := hz
    have hz0' : SpecialLinearGroup.mapGL ℝ γ' * a' = z := hz'
    have k1 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * r).map (Int.cast : ℤ → ℝ) =
        (z : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← hz0, Units.val_mul, coe_mapGL, har]
      exact Matrix.map_mul (f := Int.castRingHom ℝ)
    have k2 : ((γ' : Matrix (Fin 2) (Fin 2) ℤ) * r').map (Int.cast : ℤ → ℝ) =
        (z : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← hz0', Units.val_mul, coe_mapGL, har']
      exact Matrix.map_mul (f := Int.castRingHom ℝ)
    exact k1.trans k2.symm
  have hinv : ((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * γ' = 1 :=
    congrArg Subtype.val (inv_mul_cancel γ')
  have h2 : ((γ'⁻¹ * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * r = r' := by
    change ((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * γ * r = r'
    rw [Matrix.mul_assoc, hmat, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  obtain ⟨rfl, -⟩ := WLight.modularPolynomialReps_eq_of_mul_eq hr hr' _ h2
  exact Units.ext (har.trans har'.symm)

/-- For a prime $p$, main's `ModularForm.heckeT k p f` is the sum of $f \mid_k a$ over
`heckeCosetReps p`. -/
theorem sum_heckeCosetReps (hp : p.Prime) (f : UpperHalfPlane → ℂ) :
    ∑ a ∈ heckeCosetReps p, f ∣[k] a = ModularForm.heckeT k p f := by
  have hp0 := hp.ne_zero
  have hnot : heckeDiagMatrix p ∉ (Finset.range p).image (heckeUpperMatrix p) := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    have := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hj
    simp only [val_heckeUpperMatrix hp0, val_heckeDiagMatrix hp0] at this
    have h1 : (p : ℝ) = 1 := by simpa using this.symm
    exact hp.one_lt.ne' (by exact_mod_cast h1)
  have hinj : Set.InjOn (heckeUpperMatrix p) (Finset.range p : Set ℕ) := by
    intro j _ j' _ h
    have := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp only [val_heckeUpperMatrix hp0] at this
    exact_mod_cast (by simpa using this : (j : ℝ) = j')
  rw [heckeCosetReps, Finset.sum_insert hnot, Finset.sum_image hinj, ModularForm.heckeT_def,
    add_comm]

/-- **Agreement of $[\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)]_k$ with
main's $T_p$.** For a prime $p$ not dividing $N$ and a cusp form $f$ of weight $k$ for
$\Gamma_0(N)$, the double coset operator of $\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$, in
Mathlib's normalization of the slash action, is main's `CuspForm.heckeTLin`:

$$f \mid [\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)]_k =
\sum_{j=0}^{p-1} f \mid_k
\begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix} + f \mid_k \begin{pmatrix} p & 0 \\ 0 & 1
\end{pmatrix}.$$ -/
theorem doubleCosetMap_diag_eq_heckeTLin [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) k) :
    doubleCosetMap ((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ))
      (intMatrixToGL _ (det_diag_ne_zero hp)) f = heckeTLin k hp hpN f := by
  apply DFunLike.coe_injective
  rw [coe_doubleCosetMap_eq_sum _ _ f (doubleCoset_diag_eq_iUnion hp hpN)
    (fun a ha a' ha' h => heckeCosetReps_disjoint hp ha ha' h), coe_heckeTLin_apply,
    sum_heckeCosetReps hp]

/-- The double coset operator of $\alpha = 1$ is the identity. -/
theorem doubleCosetMap_one (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (f : CuspForm Γ k) :
    doubleCosetMap Γ 1 f = f := by
  apply DFunLike.coe_injective
  rw [coe_doubleCosetMap_eq_sum Γ 1 f (t := {1})]
  · simp
  · simp [map_one, Set.mul_singleton, coe_mul_coe]
  · simp

/-- The identity matrix as an element of $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem intMatrixToGL_one (h : (!![1, 0; 0, ((1 : ℕ) : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0) :
    intMatrixToGL !![1, 0; 0, ((1 : ℕ) : ℤ)] h = 1 := by
  apply Units.ext
  ext i l
  fin_cases i <;> fin_cases l <;> simp [intMatrixToGL]

/-- $T_1 = [\Gamma \cdot 1 \cdot \Gamma]_k$ is the identity. -/
theorem heckeTm_apply_of_eq_one (N : ℕ) [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma1 N ≤ Γ) (m : ℕ) (hm : m ≠ 0) (h : m = 1)
    (f : CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) :
    heckeTm N hΓ m hm f = f := by
  subst h
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  rw [heckeTm, coe_doubleCosetOperator, intMatrixToGL_one, doubleCosetMap_one]

/-- For $\Gamma = \Gamma_0(N)$ and a prime $p$ not dividing $N$, the integral $\beta$ with
$\det \beta = p$ and $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \pmod N$ represent
exactly one double coset: all of them lie in
$\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$, and
$\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$ is one of them. They need not fill it. So the
operator $T_p$ of `CuspForm.heckeTq` is the double coset operator of that double coset. -/
theorem heckeTq_Gamma0_apply_of_eq [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (q : ℕ) (hq : q ≠ 0)
    (h : q = p) (f : CuspForm (Gamma0 N) k) :
    heckeTq N (Gamma1_in_Gamma0 N) q hq f =
      doubleCosetMap ((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ))
        (intMatrixToGL _ (det_diag_ne_zero hp)) f := by
  subst h
  have hD : (!![1, 0; 0, (q : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = q := by
    simp [Matrix.det_fin_two_of]
  have hDN : (!![1, 0; 0, (q : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) =
      !![1, 0; 0, (q : ZMod N)] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  rw [heckeTq_apply_eq_sum N (Gamma1_in_Gamma0 N) q hq {!![1, 0; 0, (q : ℤ)]}
    (fun b hb => (Finset.mem_singleton.1 hb) ▸ ⟨hD, hDN⟩) ?_ ?_ f]
  · rw [Finset.sum_eq_single_of_mem ⟨_, Finset.mem_singleton_self _⟩ (Finset.mem_attach _ _)]
    intro b _ hb
    exact absurd (Subtype.ext (Finset.mem_singleton.1 b.2)) hb
  · intro β hβ hβN
    refine ⟨_, Finset.mem_singleton_self _, (doubleCoset_eq_of_mem _ ?_).symm⟩
    refine (mem_doubleCoset_diag_iff hp hpN β).2 ⟨hβ, ?_⟩
    have := congrFun (congrFun hβN 1) 0
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  · intro b hb b' hb' _
    rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hb']

/-- For a prime $p$ not dividing $N$, the part of $p$ supported on the primes dividing $N$ is $1$.
-/
theorem levelPart_prime (hp : p.Prime) (hpN : ¬ p ∣ N) : levelPart N p = 1 := by
  rw [levelPart, hp.factorization, Finsupp.prod_single_index (by simp)]
  simp [hpN]

/-- For a prime $p$ not dividing $N$, the part of $p$ prime to $N$ is $p$. -/
theorem primeToPart_prime (hp : p.Prime) (hpN : ¬ p ∣ N) : primeToPart N p = p := by
  rw [primeToPart, hp.factorization, Finsupp.prod_single_index (by simp)]
  simp [hpN]

/-- **Shimura's $T_p$ at level $N$ is main's $T_p$, in Mathlib's normalization.** For
$\Gamma = \Gamma_0(N)$, a prime $p$ not dividing $N$ and a cusp form $f$ of weight $k$ for
$\Gamma_0(N)$, the Hecke operator $T_p$ of `CuspForm.heckeT` agrees with main's
`CuspForm.heckeTLin`, the sum of $f \mid_k \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}$,
$0 \le j < p$, and $f \mid_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}$. Here `CuspForm.heckeT`
follows Shimura's definition, $T_p = T_1 T_p$ with $T_p$ the sum over the double cosets of the
integral $\beta$ with $\det \beta = p$ and
$\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \pmod N$, but with Mathlib's slash
action, whose factor $\det(\alpha)^{k-1}$ differs from Shimura's $\det(\alpha)^{k/2}$ unless
$k = 2$; at $k = 2$ this is Shimura's $T_p$.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc. Japan 25 (1973), 523–544, §1, p. 525 (the definition of $T_q$, with weight-two double coset
operators). -/
theorem heckeT_Gamma0_eq_heckeTLin [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) k) :
    heckeT N (Gamma1_in_Gamma0 N) p hp.ne_zero f = heckeTLin k hp hpN f := by
  rw [heckeT_apply, heckeTm_apply_of_eq_one N _ _ _ (levelPart_prime hp hpN),
    heckeTq_Gamma0_apply_of_eq hp hpN _ _ (primeToPart_prime hp hpN),
    doubleCosetMap_diag_eq_heckeTLin]

/-- The operator $T_q$ of `CuspForm.heckeTq` for $q = 1$ is the identity, for
$\Gamma_1(N) \le \Gamma$: the integral $\beta$ with $\det \beta = 1$ and $\beta \equiv 1 \pmod N$
lie in the principal congruence subgroup $\Gamma(N) \subseteq \Gamma_1(N) \subseteq \Gamma$, so they
represent exactly one double coset, $\Gamma \cdot 1 \cdot \Gamma$, and $1$ is one of them. -/
theorem heckeTq_apply_of_eq_one (N : ℕ) [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma1 N ≤ Γ) (q : ℕ) (hq : q ≠ 0) (h : q = 1)
    (f : CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) :
    heckeTq N hΓ q hq f = f := by
  subst h
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have hD : (!![1, 0; 0, ((1 : ℕ) : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = (1 : ℕ) := by
    simp [Matrix.det_fin_two_of]
  have hDN : (!![1, 0; 0, ((1 : ℕ) : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) =
      !![1, 0; 0, ((1 : ℕ) : ZMod N)] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  rw [heckeTq_apply_eq_sum N hΓ 1 hq {!![1, 0; 0, ((1 : ℕ) : ℤ)]}
    (fun b hb => (Finset.mem_singleton.1 hb) ▸ ⟨hD, hDN⟩) ?_ ?_ f]
  · rw [Finset.sum_eq_single_of_mem ⟨_, Finset.mem_singleton_self _⟩ (Finset.mem_attach _ _)]
    · rw [intMatrixToGL_one, doubleCosetMap_one]
    · intro b _ hb
      exact absurd (Subtype.ext (Finset.mem_singleton.1 b.2)) hb
  · intro β hβ hβN
    refine ⟨_, Finset.mem_singleton_self _, (doubleCoset_eq_of_mem _ ?_).symm⟩
    let g : SL(2, ℤ) := ⟨β, by rw [hβ]; simp⟩
    have hg : g ∈ Γ := by
      apply hΓ
      rw [Gamma1_mem]
      have e : ∀ i l, ((β i l : ℤ) : ZMod N) =
          (!![1, 0; 0, ((1 : ℕ) : ZMod N)] : Matrix (Fin 2) (Fin 2) (ZMod N)) i l :=
        fun i l => congrFun (congrFun hβN i) l
      refine ⟨?_, ?_, ?_⟩
      · simpa using e 0 0
      · simpa using e 1 1
      · simpa using e 1 0
    rw [mem_intSet_mul_iff]
    refine ⟨g, hg, 1, Γ.one_mem, ?_⟩
    rw [Nat.cast_one, ← Matrix.one_fin_two]
    change β = β * 1 * 1
    simp
  · intro b hb b' hb' _
    rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hb']

theorem levelPart_one (N : ℕ) : levelPart N 1 = 1 := by
  simp [levelPart]

theorem primeToPart_one (N : ℕ) : primeToPart N 1 = 1 := by
  simp [primeToPart]

/-- **$T_1$ is the identity.** For $\Gamma_1(N) \le \Gamma$, the operator $T_1$ of `CuspForm.heckeT`
is the identity on the cusp forms of weight $k$ for $\Gamma$.

From the definition in G. Shimura, *On the factors of the jacobian variety of a modular function
field*, J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525, there for
$\Gamma_1(N) \le \Gamma \le \Gamma_0(N)$. -/
theorem heckeT_one (N : ℕ) [NeZero N] {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma1 N ≤ Γ)
    (f : CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) :
    heckeT N hΓ 1 one_ne_zero f = f := by
  rw [heckeT_apply, heckeTm_apply_of_eq_one N hΓ _ _ (levelPart_one N),
    heckeTq_apply_of_eq_one N hΓ _ _ (primeToPart_one N)]

/-- **Normalized common eigenfunctions of the $T_n$.** A cusp form $f$ of weight $k$ for $\Gamma$,
$\Gamma_1(N) \le \Gamma \le \mathrm{SL}_2(\mathbb{Z})$ (Shimura takes $\Gamma \le \Gamma_0(N)$),
with $q$-expansion $f(z) = \sum_n a_n e^{2 \pi i n z}$ (`UpperHalfPlane.qExpansion 1`, of period
$1$), is a normalized common eigenfunction of the $T_n$ if $a_1 = 1$ and $f \mid T_n = a_n f$ for
all $n \ge 1$.

The operators $T_n$ are those of `CuspForm.heckeT`, in Mathlib's normalization of the slash action.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math.
Soc. Japan 25 (1973), 523–544, p. 526 (common eigenfunctions with $a_1 = 1$ and
$f \mid T_n = a_n f$, in weight two). -/
def IsNormalizedCommonEigenfunction (N : ℕ) [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma1 N ≤ Γ) (f : CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) k) : Prop :=
  (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
    ∀ (n : ℕ) (hn : n ≠ 0), heckeT N hΓ n hn f = (UpperHalfPlane.qExpansion 1 f).coeff n • f

end CuspForm

end
