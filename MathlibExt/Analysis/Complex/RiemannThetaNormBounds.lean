/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaDavidBound
public import MathlibExt.Analysis.Complex.RiemannThetaDuplication

/-!
# Bounds for the norm of the theta function

For `τ` in the Siegel upper half space `𝔖_g`, write `Y = Im τ`, and for `r > 0` let
`Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`. This file proves Proposition 5.5 of F. Pazuki,
*Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in
arXiv:0907.1458v2, pp. 18–19, with the constant `c_D(g)` of the unconditional bound
`Siegel.thetaNorm_sq_le_pow_mul_det_rpow` in item (ii), and the two-sided bound that Pazuki
deduces from it:

1. for every `τ ∈ 𝔖_g` and every even `r > 0`, `max_{e ∈ Z_r(τ)} ‖θ‖²(τ, e) ≥ (det Y)^{1/2}`;
2. for every `τ ∈ 𝔉_g` and `z ∈ ℂ^g`, `‖θ‖²(τ, z) ≤ c_D(g) (det Y)^{1/2}`, with
   `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` and `c₀ = (g μ_g)⁻¹` (`Siegel.davidC₀`);
3. in particular, for every `τ ∈ 𝔉_g` and every even `r > 0`,
   `(g/4) log 2 ≤ ½ log(2^{g/2} ∑_{e ∈ Z_r(τ)} ‖θ‖²(τ, e)) - ¼ log det Y`
   `≤ ½ log c_D(g) + (g/4) log 2 + g log r`.

Pazuki states item 2 with the constant `c(g) = (2 + (2/3^{1/4}) 2^{g³/4})^g`, citing Graftieaux;
here it carries the constant `c_D(g)` of the proof of the unconditional bound
`Siegel.thetaNorm_sq_le_pow_mul_det_rpow` (David's argument with `c₀ = (g μ_g)⁻¹` and the bound
`2/(1 - e^{-πcκ})` for each Gaussian sum), and the third bound carries `c_D(g)` in place of `c(g)`
accordingly.

The maximum and the sum are stated here over the `r^{2g}` points `e(a, b) = (1/r)(τa + b)` with
`a, b ∈ {0, …, r-1}^g` (`Siegel.torsionPoint`). Every point `(1/r)(τa + b)` with `a, b ∈ ℤ^g` has
the same theta norm as one of them, the one at the residues of `a, b` modulo `r`
(`Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint`), since `‖θ‖(τ, ·)` is invariant under
translation by `ℤ^g + τℤ^g` (`Siegel.thetaNorm_add_lattice`); so the maximum over these points is
the maximum over `Z_r(τ)`. For `r > 0` these points represent each class of `Z_r(τ)` exactly once,
so the sum over them is Pazuki's sum over `Z_r(τ)`; that identification, including the uniqueness
of the representatives, is not proved here.

## Main definitions

* `Siegel.torsionPoint τ r a b`: the point `(1/r)(τa + b) ∈ ℂ^g` for `a, b ∈ {0, …, r-1}^g`.
* `Siegel.davidThetaConst g`: the constant `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` of the
  unconditional bound.

## Main results

* `Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint`: every point of `(1/r)(ℤ^g + τℤ^g)` has the
  theta norm of some `e(a, b)`.
* `Siegel.exists_det_rpow_le_thetaNorm_sq_torsionPoint`: some `e(a, b)` has
  `‖θ‖²(τ, e(a, b)) ≥ (det Y)^{1/2}`, for `τ ∈ 𝔖_g` and `r > 0` even.
* `Siegel.det_rpow_le_sup'_thetaNorm_sq`: the same as a maximum, Pazuki's Proposition 5.5 (i).
* `Siegel.det_rpow_le_sum_thetaNorm_sq`: `∑_{a, b} ‖θ‖²(τ, e(a, b)) ≥ (det Y)^{1/2}`.
* `Siegel.sum_thetaNorm_sq_le`: `∑_{a, b} ‖θ‖²(τ, e(a, b)) ≤ r^{2g} c_D(g) (det Y)^{1/2}` on `𝔉_g`.
* `Siegel.log_thetaNorm_sum_bounds`: the two-sided logarithmic bound on `𝔉_g`.
* `Siegel.pazuki_thetaNorm_bounds`: Proposition 5.5 and its consequence, as one statement.
-/

@[expose] public section

open Complex Matrix
open scoped Real

namespace Siegel

variable {g : ℕ}

/-- The point `e(a, b) = (1/r)(τa + b) ∈ ℂ^g` for `a, b ∈ {0, …, r-1}^g`, with `{0, …, r-1}`
represented by `Fin r`. Every point of `(1/r)(ℤ^g + τℤ^g)` has the theta norm of one of these
points (`Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint`, for `τ ∈ 𝔖_g` and `r > 0`). For
`τ ∈ 𝔖_g` and `r > 0` they represent the classes of `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`,
each exactly once; that identification is not proved here. -/
noncomputable def torsionPoint (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℕ) (a b : Fin g → Fin r) :
    Fin g → ℂ :=
  (1 / r : ℂ) • (τ *ᵥ (fun i ↦ ((a i : ℕ) : ℂ)) + fun i ↦ ((b i : ℕ) : ℂ))

/-- The constant `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}`, with `c₀ = (g μ_g)⁻¹`
(`Siegel.davidC₀`), of the unconditional bound `Siegel.thetaNorm_sq_le_pow_mul_det_rpow`: the
constant of its proof (David's argument with `c₀ = (g μ_g)⁻¹` and the bound `2/(1 - e^{-πcκ})` for
each Gaussian sum). It is `1` for `g = 0`. -/
noncomputable def davidThetaConst (g : ℕ) : ℝ :=
  (2 / (1 - Real.exp (-π * (davidC₀ g * (√3 / 2))))) ^ (2 * g)

/-- `c_D(g) > 0`. -/
theorem davidThetaConst_pos (g : ℕ) : 0 < davidThetaConst g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [davidThetaConst]
  · have hc := davidC₀_pos hg
    have hκ : (0 : ℝ) < √3 / 2 := by positivity
    have hlt : Real.exp (-π * (davidC₀ g * (√3 / 2))) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos hc hκ])
    have h1 : 0 < 1 - Real.exp (-π * (davidC₀ g * (√3 / 2))) := by linarith
    unfold davidThetaConst
    positivity

/-- A nonnegative integer `n` and the natural number `n.toNat` have the same image in `ℂ`. -/
private theorem natCast_toNat_eq {n : ℤ} (hn : 0 ≤ n) : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]

/-- The residues `aᵢ mod r ∈ {0, …, r-1}` of an integral vector `a ∈ ℤ^g`. -/
private def residue (r : ℕ) [NeZero r] (a : Fin g → ℤ) : Fin g → Fin r :=
  fun i ↦ ⟨(a i % r).toNat, by
    have hr := Nat.pos_of_ne_zero (NeZero.ne r)
    have h1 := Int.emod_nonneg (a i) (by omega : (r : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (a i) (by omega : (0 : ℤ) < r)
    omega⟩

/-- `a = r ⌊a / r⌋ + (a mod r)` for `a ∈ ℤ^g`, in `ℂ^g`. -/
private theorem intCast_eq_residue (r : ℕ) [NeZero r] (a : Fin g → ℤ) :
    (fun i ↦ (a i : ℂ)) =
      (r : ℂ) • (fun i ↦ ((a i / r : ℤ) : ℂ)) + fun i ↦ ((residue r a i : ℕ) : ℂ) := by
  funext i
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, residue]
  rw [natCast_toNat_eq (Int.emod_nonneg (a i) (by omega : (r : ℤ) ≠ 0))]
  have e : (a i : ℂ) = ((a i % r + r * (a i / r) : ℤ) : ℂ) := by rw [Int.emod_add_mul_ediv]
  rw [e]
  push_cast
  ring

/-- **The points `e(a, b)` represent `(1/r)(ℤ^g + τℤ^g)` for the theta norm**: for `τ ∈ 𝔖_g`,
`r > 0` and `a, b ∈ ℤ^g`, the point `(1/r)(τa + b)` has the same theta norm as
`e(a', b') = (1/r)(τa' + b')` (`Siegel.torsionPoint`) for some `a', b' ∈ {0, …, r-1}^g`, namely
the residues of `a, b` modulo `r`: the two points differ by an element of `ℤ^g + τℤ^g`
(`Siegel.thetaNorm_add_lattice`). So the maximum of the theta norm over `(1/r)(ℤ^g + τℤ^g)` is
its maximum over the points `e(a, b)`. This does not say that distinct `a', b'` give distinct
classes of `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`; that identification, which would make a sum
over `Z_r(τ)` the sum over the points `e(a, b)`, is not proved here. -/
theorem exists_thetaNorm_eq_thetaNorm_torsionPoint {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {r : ℕ} [NeZero r] (a b : Fin g → ℤ) :
    ∃ a' b' : Fin g → Fin r,
      thetaNorm τ ((1 / r : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ))) =
        thetaNorm τ (torsionPoint τ r a' b') := by
  refine ⟨residue r a, residue r b, ?_⟩
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have key : (1 / r : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ)) =
      torsionPoint τ r (residue r a) (residue r b) +
        τ *ᵥ (fun i ↦ ((a i / r : ℤ) : ℂ)) + fun i ↦ ((b i / r : ℤ) : ℂ) := by
    rw [intCast_eq_residue r a, intCast_eq_residue r b, torsionPoint, mulVec_add, mulVec_smul]
    simp only [smul_add, smul_smul, one_div, inv_mul_cancel₀ hr, one_smul]
    abel
  rw [key, thetaNorm_add_lattice hτ _ (fun i ↦ a i / r) (fun i ↦ b i / r)]

/-- **A lower bound for the norm of the theta function at an `r`-torsion point**: for `τ ∈ 𝔖_g`
and `r > 0` even, some `a, b ∈ {0, …, r-1}^g` have `‖θ‖²(τ, e(a, b)) ≥ (det Im τ)^{1/2}`, with
`e(a, b) = (1/r)(τa + b)` (`Siegel.torsionPoint`). This is
`Siegel.exists_det_rpow_le_thetaNorm_sq` with `a, b` read in `Fin r`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5 (i), p. 18, and its proof, p. 19. -/
theorem exists_det_rpow_le_thetaNorm_sq_torsionPoint {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {r : ℕ} (hr : Even r) [NeZero r] :
    ∃ a b : Fin g → Fin r,
      (τ.map im).det ^ (1 / 2 : ℝ) ≤ thetaNorm τ (torsionPoint τ r a b) ^ 2 := by
  obtain ⟨a, b, ha, hb, h⟩ :=
    exists_det_rpow_le_thetaNorm_sq hτ hr (Nat.pos_of_ne_zero (NeZero.ne r))
  refine ⟨fun i ↦ ⟨(a i).toNat, by have := ha i; omega⟩,
    fun i ↦ ⟨(b i).toNat, by have := hb i; omega⟩, ?_⟩
  have hA : (fun i ↦ (((a i).toNat : ℕ) : ℂ)) = fun i ↦ (a i : ℂ) :=
    funext fun i ↦ natCast_toNat_eq (ha i).1
  have hB : (fun i ↦ (((b i).toNat : ℕ) : ℂ)) = fun i ↦ (b i : ℂ) :=
    funext fun i ↦ natCast_toNat_eq (hb i).1
  simpa only [torsionPoint, hA, hB] using h

/-- **Pazuki's Proposition 5.5 (i)**: for `τ ∈ 𝔖_g` and `r > 0` even,
`max_{e ∈ Z_r(τ)} ‖θ‖²(τ, e) ≥ (det Im τ)^{1/2}`, with `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`.
The maximum is taken over the `r^{2g}` points `e(a, b) = (1/r)(τa + b)` with
`a, b ∈ {0, …, r-1}^g` (`Siegel.torsionPoint`); every point of `(1/r)(ℤ^g + τℤ^g)` has the theta
norm of one of them (`Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint`), so this is the maximum
over `Z_r(τ)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5 (i), p. 18, and its proof, p. 19. -/
theorem det_rpow_le_sup'_thetaNorm_sq {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {r : ℕ} (hr : Even r) [NeZero r] :
    (τ.map im).det ^ (1 / 2 : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun p : (Fin g → Fin r) × (Fin g → Fin r) ↦ thetaNorm τ (torsionPoint τ r p.1 p.2) ^ 2 := by
  obtain ⟨a, b, h⟩ := exists_det_rpow_le_thetaNorm_sq_torsionPoint hτ hr
  exact h.trans (Finset.le_sup' (fun p : (Fin g → Fin r) × (Fin g → Fin r) ↦
    thetaNorm τ (torsionPoint τ r p.1 p.2) ^ 2) (Finset.mem_univ (a, b)))

/-- **The sum of the squared theta norms at the points `e(a, b)` is at least
`(det Im τ)^{1/2}`**: for `τ ∈ 𝔖_g` and `r > 0` even,
`∑_{a, b ∈ {0, …, r-1}^g} ‖θ‖²(τ, e(a, b)) ≥ (det Im τ)^{1/2}`, with `e(a, b) = (1/r)(τa + b)`
(`Siegel.torsionPoint`). It bounds one term (`Siegel.exists_det_rpow_le_thetaNorm_sq_torsionPoint`).
These points represent the classes of `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`, each exactly
once, so the sum is Pazuki's sum over `Z_r(τ)`; that identification is not proved here.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5, p. 19 (the lower bound in its "in
particular"). -/
theorem det_rpow_le_sum_thetaNorm_sq {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {r : ℕ} (hr : Even r) [NeZero r] :
    (τ.map im).det ^ (1 / 2 : ℝ) ≤
      ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2 := by
  obtain ⟨a, b, h⟩ := exists_det_rpow_le_thetaNorm_sq_torsionPoint hτ hr
  refine h.trans ?_
  calc thetaNorm τ (torsionPoint τ r a b) ^ 2
      ≤ ∑ b' : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b') ^ 2 :=
        Finset.single_le_sum (f := fun b' ↦ thetaNorm τ (torsionPoint τ r a b') ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a' : Fin g → Fin r, ∑ b' : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a' b') ^ 2 :=
        Finset.single_le_sum
          (f := fun a' ↦ ∑ b' : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a' b') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)

/-- **The sum of the squared theta norms at the points `e(a, b)` on `𝔉_g`**: for `τ ∈ 𝔉_g` and
every natural number `r`, the sum over the two index functions `a, b : Fin g → Fin r` satisfies
`∑_{a, b} ‖θ‖²(τ, e(a, b)) ≤ r^{2g} c_D(g) (det Im τ)^{1/2}`, with `e(a, b) = (1/r)(τa + b)`
(`Siegel.torsionPoint`) and the constant `c_D(g)` of the unconditional bound
(`Siegel.davidThetaConst`). Each of the `r^{2g}` terms is bounded by
`Siegel.thetaNorm_sq_le_pow_mul_det_rpow`. For `r = 0` and `g ≥ 1` the sum is empty. For `r > 0`
the points `e(a, b)` represent the classes of the `r`-torsion `Z_r(τ)`, each exactly once, so the
sum is Pazuki's sum over `Z_r(τ)`; that identification is not proved here.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5, p. 19 (the upper bound in its "in
particular", from item (ii)); S. David, *Fonctions thêta et points de torsion des variétés
abéliennes*, Compositio Math. 78 (1991), 121–160, Lemma 3.4, p. 128. -/
theorem sum_thetaNorm_sq_le {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g)
    (r : ℕ) :
    ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2 ≤
      (r : ℝ) ^ (2 * g) * davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) := by
  calc ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2
      ≤ ∑ _a : Fin g → Fin r, ∑ _b : Fin g → Fin r,
          davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          thetaNorm_sq_le_pow_mul_det_rpow hτ _
    _ = (r : ℝ) ^ (2 * g) * davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- **Pazuki's two-sided bound for the theta norms at the points `e(a, b)`**: for
`τ ∈ 𝔉_g` and `r > 0` even, with `Y = Im τ` and `S = ∑_{a, b ∈ {0, …, r-1}^g} ‖θ‖²(τ, e(a, b))`,
where `e(a, b) = (1/r)(τa + b)` (`Siegel.torsionPoint`),
`(g/4) log 2 ≤ ½ log(2^{g/2} S) - ¼ log det Y ≤ ½ log c_D(g) + (g/4) log 2 + g log r`, with
the constant `c_D(g)` of the unconditional bound (`Siegel.davidThetaConst`). It follows from
`(det Y)^{1/2} ≤ S ≤ r^{2g} c_D(g) (det Y)^{1/2}` (`Siegel.det_rpow_le_sum_thetaNorm_sq`,
`Siegel.sum_thetaNorm_sq_le`).

Pazuki states it for the sum over `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`, which the points
`e(a, b)` represent, each class exactly once (an identification not proved here), and states the
upper bound with his constant `c(g)` in place of `c_D(g)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5, "in particular", p. 19. -/
theorem log_thetaNorm_sum_bounds {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g)
    {r : ℕ} (hr : Even r) [NeZero r] :
    (g / 4 : ℝ) * Real.log 2 ≤
        1 / 2 * Real.log ((2 : ℝ) ^ ((g : ℝ) / 2) *
          ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2) -
          1 / 4 * Real.log (τ.map im).det ∧
      1 / 2 * Real.log ((2 : ℝ) ^ ((g : ℝ) / 2) *
          ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2) -
          1 / 4 * Real.log (τ.map im).det ≤
        1 / 2 * Real.log (davidThetaConst g) + g / 4 * Real.log 2 + g * Real.log r := by
  set S := ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2
  set D := (τ.map im).det
  have hD : 0 < D := hτ.1.2.det_pos
  have hDr : 0 < D ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hD _
  have hlow : D ^ (1 / 2 : ℝ) ≤ S := det_rpow_le_sum_thetaNorm_sq hτ.1 hr
  have hup : S ≤ (r : ℝ) ^ (2 * g) * davidThetaConst g * D ^ (1 / 2 : ℝ) :=
    sum_thetaNorm_sq_le hτ r
  have hS : 0 < S := hDr.trans_le hlow
  have hc := davidThetaConst_pos g
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hlogS : Real.log ((2 : ℝ) ^ ((g : ℝ) / 2) * S) = (g / 2) * Real.log 2 + Real.log S := by
    rw [Real.log_mul (by positivity) hS.ne', Real.log_rpow two_pos]
  have hlogD : Real.log (D ^ (1 / 2 : ℝ)) = 1 / 2 * Real.log D := Real.log_rpow hD _
  have h1 : 1 / 2 * Real.log D ≤ Real.log S := hlogD ▸ Real.log_le_log hDr hlow
  have h2 : Real.log S ≤ (2 * g) * Real.log r + Real.log (davidThetaConst g) +
      1 / 2 * Real.log D := by
    have h := Real.log_le_log hS hup
    rw [Real.log_mul (by positivity) hDr.ne', Real.log_mul (by positivity) hc.ne',
      Real.log_pow, hlogD] at h
    push_cast at h
    exact h
  rw [hlogS]
  constructor <;> linarith

/-- **Pazuki's Proposition 5.5, with the constant of the unconditional bound, and its
consequence**: let `r > 0` be even, `Y = Im τ`, and `e(a, b) = (1/r)(τa + b)` for
`a, b ∈ {0, …, r-1}^g` (`Siegel.torsionPoint`). Then

1. for every `τ ∈ 𝔖_g`, `max_{a, b} ‖θ‖²(τ, e(a, b)) ≥ (det Y)^{1/2}`;
2. for every `τ ∈ 𝔉_g` and `z ∈ ℂ^g`, `‖θ‖²(τ, z) ≤ c_D(g) (det Y)^{1/2}`, with the constant
   `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` (`Siegel.davidThetaConst`);
3. for every `τ ∈ 𝔉_g`, with `S = ∑_{a, b} ‖θ‖²(τ, e(a, b))`,
   `(g/4) log 2 ≤ ½ log(2^{g/2} S) - ¼ log det Y ≤ ½ log c_D(g) + (g/4) log 2 + g log r`.

Every point of `(1/r)(ℤ^g + τℤ^g)` has the theta norm of some `e(a, b)`
(`Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint`), so the maximum in item 1 is the maximum over
`Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`, as in Pazuki's item (i). Pazuki's `S` is the sum over
`Z_r(τ)`; that the points `e(a, b)` represent each class of `Z_r(τ)` exactly once, which identifies
it with the `S` here, is not proved here. Pazuki states item 2, and the upper bound of item 3,
with the constant `c(g) = (2 + (2/3^{1/4}) 2^{g³/4})^g`, citing Graftieaux; here they carry the
constant `c_D(g)` of the proof of the unconditional bound.

Sources: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5 and its proof, pp. 18–19; S. David,
*Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991),
121–160, Lemma 3.4, p. 128, and §6, Lemme 6.1, p. 157. -/
theorem pazuki_thetaNorm_bounds {r : ℕ} (hr : Even r) [NeZero r] :
    (∀ τ ∈ upperHalfSpace g, (τ.map im).det ^ (1 / 2 : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun p : (Fin g → Fin r) × (Fin g → Fin r) ↦
          thetaNorm τ (torsionPoint τ r p.1 p.2) ^ 2) ∧
    (∀ τ ∈ fundamentalDomain g, ∀ z : Fin g → ℂ,
      thetaNorm τ z ^ 2 ≤ davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ)) ∧
    (∀ τ ∈ fundamentalDomain g,
      (g / 4 : ℝ) * Real.log 2 ≤
          1 / 2 * Real.log ((2 : ℝ) ^ ((g : ℝ) / 2) *
            ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2) -
            1 / 4 * Real.log (τ.map im).det ∧
        1 / 2 * Real.log ((2 : ℝ) ^ ((g : ℝ) / 2) *
            ∑ a : Fin g → Fin r, ∑ b : Fin g → Fin r, thetaNorm τ (torsionPoint τ r a b) ^ 2) -
            1 / 4 * Real.log (τ.map im).det ≤
          1 / 2 * Real.log (davidThetaConst g) + g / 4 * Real.log 2 + g * Real.log r) :=
  ⟨fun _ hτ ↦ det_rpow_le_sup'_thetaNorm_sq hτ hr,
    fun _ hτ z ↦ thetaNorm_sq_le_pow_mul_det_rpow hτ z,
    fun _ hτ ↦ log_thetaNorm_sum_bounds hτ hr⟩

end Siegel
