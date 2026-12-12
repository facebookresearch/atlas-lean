/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GowersInverseEnergy
public import MathlibExt.Combinatorics.Additive.GowersPhaseLinearization
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrization and integration of a bilinear phase

The symmetry argument and quadratic modulation in steps 2 and 3 of §6 of Green and Tao,
*An inverse theorem for the Gowers `U³(G)` norm*, arXiv:math/0503014.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace MathlibExt.Combinatorics.Additive.GowersNorm

local notation "𝔽" => ZMod 5
local notation "χ₅" => (ZMod.stdAddChar (N := 5))

private theorem norm_phase (t : 𝔽) : ‖χ₅ t‖ = 1 := AddChar.norm_apply χ₅ t

private theorem phase_sub (a b : 𝔽) : χ₅ (a - b) = χ₅ a * conj (χ₅ b) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

private theorem norm_expect_exists {I : Type*} [Fintype I] [Nonempty I] (f : I → ℂ) :
    ∃ i, ‖𝔼 j, f j‖ ≤ ‖f i‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect univ_nonempty
    (RCLike.norm_expect_le (K := ℂ) (s := univ) (f := f))
  exact ⟨i, hi⟩

private theorem expect_translate {G I M : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    [Nonempty I] [AddCommMonoid M] [Module ℚ≥0 M] (i : I → G) (f : G → M) :
    (𝔼 y, 𝔼 x, f (y + i x)) = 𝔼 y, f y := by
  rw [Finset.expect_comm]
  have h (x : I) : (𝔼 y, f (y + i x)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addRight (i x)) _ _ fun _ => rfl
  simp_rw [h, Fintype.expect_const]

private theorem cs_weighted {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) : ‖𝔼 x, a x * b x‖ ^ 2 ≤ 𝔼 x, ‖b x‖ ^ 2 := by
  have h : ‖𝔼 x, a x * b x‖ ≤ 𝔼 x, ‖b x‖ :=
    (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun x _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha x))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    simpa using Finset.expect_mul_sq_le_sq_mul_sq univ (fun x => ‖b x‖) (fun _ => (1 : ℝ)))

private theorem ofReal_norm_expect_sq {I : Type*} [Fintype I] (a : I → ℂ) :
    ((‖𝔼 x, a x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x, 𝔼 y, a x * conj (a y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', show conj (𝔼 x, a x) = 𝔼 x, conj (a x) by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast],
    Fintype.expect_mul_expect]

section Symmetry

variable {G : Type*} [AddCommGroup G] [Module 𝔽 G] [Fintype G]

open Classical in
private theorem expect_phase_bilinear (A : G →ₗ[𝔽] G →ₗ[𝔽] 𝔽) (t : G) :
    (𝔼 x, χ₅ (A x t)) = if t ∈ A.flip.ker then 1 else 0 := by
  let ψ := AddChar.compAddMonoidHom χ₅ (A.flip t).toAddMonoidHom
  have hψ : ψ = 0 ↔ t ∈ A.flip.ker := by
    constructor
    · intro h
      apply LinearMap.mem_ker.mpr
      ext x
      change A.flip t x = 0
      apply ZMod.injective_stdAddChar (N := 5)
      rw [AddChar.map_zero_eq_one]
      exact congrArg (fun p : AddChar G ℂ => p x) h
    · intro h
      ext x
      change χ₅ (A.flip t x) = 1
      rw [LinearMap.mem_ker.mp h, LinearMap.zero_apply, AddChar.map_zero_eq_one]
  exact (AddChar.expect_eq_ite ψ).trans (by simp only [hψ])

private theorem norm_bilinear_sq_le (A : G →ₗ[𝔽] G →ₗ[𝔽] 𝔽) (a b : G → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, a x * b y * χ₅ (A x y)‖ ^ 2 ≤
      (Nat.card A.flip.ker : ℝ) / (Fintype.card G : ℝ) := by
  classical
  let v (x y : G) : ℂ := b y * χ₅ (A x y)
  have hsplit : (𝔼 x, 𝔼 y, a x * b y * χ₅ (A x y)) = 𝔼 x, a x * (𝔼 y, v x y) := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.mul_expect]
    simp only [v, mul_assoc]
  rw [hsplit]
  refine (cs_weighted a _ ha).trans ?_
  have he : ((𝔼 x, ‖𝔼 y, v x y‖ ^ 2 : ℝ) : ℂ) =
      𝔼 y, 𝔼 t, b y * conj (b (y - t)) * (if t ∈ A.flip.ker then 1 else 0) := by
    simp_rw [Complex.ofReal_expect, ofReal_norm_expect_sq]
    have hsub (x y : G) :
        (𝔼 z, v x y * conj (v x z)) = 𝔼 t, b y * conj (b (y - t)) * χ₅ (A x t) := by
      refine (Fintype.expect_equiv (Equiv.subLeft y) _ _ (fun t => ?_)).symm
      simp only [Equiv.subLeft_apply, v, map_mul]
      rw [← show A x y - A x (y - t) = A x t by rw [← map_sub, sub_sub_cancel], phase_sub]
      ring
    simp_rw [hsub]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun t _ => ?_
    rw [← Finset.mul_expect, expect_phase_bilinear]
  have hreal : 0 ≤ 𝔼 x, ‖𝔼 y, v x y‖ ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖((𝔼 x, ‖𝔼 y, v x y‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hreal]
    _ ≤ 𝔼 y : G, 𝔼 t : G, if t ∈ A.flip.ker then (1 : ℝ) else 0 := by
      rw [he]
      refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun y _ =>
        (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun t _ => ?_))
      split_ifs
      · simpa [norm_mul, Complex.norm_conj] using
          mul_le_mul (hb y) (hb (y - t)) (norm_nonneg _) zero_le_one
      · simp
    _ = _ := by
      rw [Fintype.expect_const]
      simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
      rw [Fintype.card_subtype]

private theorem symmetry_density (B : G →ₗ[𝔽] G →ₗ[𝔽] 𝔽) (a b f : G → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 h, 𝔼 x, a h * b (x + h) * f x * χ₅ (B h x)‖ ^ 4 ≤
      (Nat.card (B - B.flip).flip.ker : ℝ) / (Fintype.card G : ℝ) := by
  let v (h x : G) : ℂ := f x * b (x + h) * χ₅ (B h x)
  have hfirst : ‖𝔼 h, 𝔼 x, a h * b (x + h) * f x * χ₅ (B h x)‖ ^ 2 ≤
      𝔼 h, ‖𝔼 x, v h x‖ ^ 2 := by
    have heq : (𝔼 h, 𝔼 x, a h * b (x + h) * f x * χ₅ (B h x)) = 𝔼 h, a h * (𝔼 x, v h x) := by
      refine Finset.expect_congr rfl fun h _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      dsimp [v]; ring
    rw [heq]
    exact cs_weighted _ _ ha
  let p (z x : G) : ℂ := f x * conj (b (z - x)) * χ₅ (B z x - B x x)
  let q (z y : G) : ℂ := conj (f y) * b (z - y) * χ₅ (B y y - B z y)
  let C (z : G) : ℂ := 𝔼 x, 𝔼 y, p z x * q z y * χ₅ ((B - B.flip) x y)
  have he : ((𝔼 h, ‖𝔼 x, v h x‖ ^ 2 : ℝ) : ℂ) = 𝔼 z, C z := by
    simp_rw [Complex.ofReal_expect, ofReal_norm_expect_sq]
    rw [Finset.expect_comm]
    trans (𝔼 x : G, 𝔼 y : G, 𝔼 z : G, p z x * q z y * χ₅ ((B - B.flip) x y))
    · refine Finset.expect_congr rfl fun x _ => ?_
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun y _ => ?_
      refine Fintype.expect_equiv (Equiv.addRight (x + y)) _ _ fun h => ?_
      simp only [Equiv.coe_addRight]
      dsimp [v, p, q]
      rw [show h + (x + y) - x = y + h by abel, show h + (x + y) - y = x + h by abel]
      simp only [map_mul, ← AddChar.map_neg_eq_conj]
      have hphase : B h x + -(B h y) =
          (B (h + (x + y)) x - B x x) + (B y y - B (h + (x + y)) y) + (B - B.flip) x y := by
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply]
        ring
      have hphase' := congrArg (fun t : 𝔽 => χ₅ t) hphase
      simp only [AddChar.map_add_eq_mul] at hphase'
      calc
        _ = (f x * conj (f y) * b (x + h) * conj (b (y + h))) *
            (χ₅ (B h x) * χ₅ (-(B h y))) := by
          simp only [AddChar.map_neg_eq_conj]; ring
        _ = _ := by rw [hphase']; simp only [LinearMap.sub_apply, LinearMap.flip_apply]; ring
    · trans (𝔼 x : G, 𝔼 z : G, 𝔼 y : G, p z x * q z y * χ₅ ((B - B.flip) x y))
      · exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
      · exact Finset.expect_comm _ _ _
  obtain ⟨z, hz⟩ := norm_expect_exists C
  have hn : 0 ≤ 𝔼 h, ‖𝔼 x, v h x‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hsecond : (𝔼 h, ‖𝔼 x, v h x‖ ^ 2 : ℝ) ≤ ‖C z‖ := by
    rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, he]
    exact hz
  have hp (x : G) : ‖p z x‖ ≤ 1 := by
    simpa only [p, norm_mul, Complex.norm_conj, norm_phase, mul_one] using
      mul_le_mul (hf x) (hb (z - x)) (norm_nonneg _) (by positivity : 0 ≤ (1 : ℝ))
  have hq (y : G) : ‖q z y‖ ≤ 1 := by
    simpa only [q, norm_mul, Complex.norm_conj, norm_phase, mul_one] using
      mul_le_mul (hf y) (hb (z - y)) (norm_nonneg _) (by positivity : 0 ≤ (1 : ℝ))
  have h := (pow_le_pow_left₀ (sq_nonneg _) (hfirst.trans hsecond) 2).trans
    (norm_bilinear_sq_le _ _ _ hp hq)
  simpa only [← pow_mul] using h

end Symmetry

section Integration

variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Fintype E]

private theorem card_coprime_two (G : Type*) [AddCommGroup G] [Module 𝔽 G] [Fintype G] :
    (Fintype.card G).Coprime 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]
  exact Nat.Coprime.pow_left _ (by decide)

private theorem sq_le_five_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ (5 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      have hn : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h : ((↑(n + 1) : ℝ) + 1) ^ 2 ≤ 5 * (↑(n + 1) : ℝ) ^ 2 := by
        nlinarith only [hn, sq_nonneg ((↑(n + 1) : ℝ) - 1)]
      rw [Nat.cast_succ, pow_succ' (5 : ℝ) (n + 1)]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem codim_of_density {G : Type*} [AddCommGroup G] [Module 𝔽 G] [Fintype G]
    (R : Submodule 𝔽 G) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ^ 4 ≤ (Nat.card R : ℝ) / (Fintype.card G : ℝ)) :
    (Module.finrank 𝔽 (G ⧸ R) : ℝ) ≤ (δ ^ 2)⁻¹ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let r := Module.finrank 𝔽 (G ⧸ R)
  have hcard : (Fintype.card G : ℝ) = (Nat.card R : ℝ) * (5 : ℝ) ^ r := by
    have h := R.card_eq_card_quotient_mul_card
    rw [Nat.card_eq_fintype_card (α := G), Module.natCard_eq_pow_finrank (K := 𝔽) (V := G ⧸ R),
      Nat.card_eq_fintype_card (α := 𝔽), ZMod.card] at h
    exact_mod_cast h
  have rp : 0 < (Nat.card R : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hratio : (Nat.card R : ℝ) / (Fintype.card G : ℝ) = ((5 : ℝ) ^ r)⁻¹ := by
    rw [hcard, div_mul_eq_div_div, div_self rp.ne', one_div]
  rw [hratio] at hd
  have h : (5 : ℝ) ^ r ≤ (δ ^ 4)⁻¹ := (le_inv_comm₀ (pow_pos hδ _) (by positivity)).mp hd
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hp : ((δ ^ 2)⁻¹ : ℝ) ^ 2 = (δ ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hp]
  exact (sq_le_five_pow r).trans h

open Classical in
private theorem exists_symmetric_restriction (V : Submodule 𝔽 E) (B : V →ₗ[𝔽] E →ₗ[𝔽] 𝔽)
    (a : V → ℂ) (b f : E → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hc : δ ≤ ‖𝔼 h : V, 𝔼 x : E, a h * b (x + (h : E)) * f x * χ₅ (B h x)‖) :
    ∃ R : Submodule 𝔽 V, (Module.finrank 𝔽 (V ⧸ R) : ℝ) ≤ (δ ^ 2)⁻¹ ∧
      ∀ v w : R, B (v : V) (w : V) = B (w : V) (v : V) := by
  classical
  let P : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽 :=
    { toFun := fun h => (B h).comp V.subtype
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r h; ext z; simp }
  let A := P - P.flip
  let R := A.flip.ker
  let T (h : V) (x : E) := a h * b (x + (h : E)) * f x * χ₅ (B h x)
  have ht : (𝔼 h : V, 𝔼 x : E, T h x) = 𝔼 y : E, 𝔼 h : V, 𝔼 x : V, T h (y + x) := by
    rw [Finset.expect_comm]
    calc
      _ = 𝔼 y : E, 𝔼 x : V, 𝔼 h : V, T h (y + x) :=
        (expect_translate (fun x : V => (x : E)) fun y => 𝔼 h : V, T h y).symm
      _ = _ := Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  obtain ⟨y, hy⟩ := norm_expect_exists (fun y : E => 𝔼 h : V, 𝔼 x : V, T h (y + x))
  have hδ' : δ ≤ ‖𝔼 h : V, 𝔼 x : V, T h (y + x)‖ := hc.trans (ht ▸ hy)
  let a' (h : V) := a h * χ₅ (B h y)
  have he (h x : V) : T h (y + x) =
      a' h * b (y + ((x + h : V) : E)) * f (y + x) * χ₅ (P h x) := by
    change a h * b (y + (x : E) + h) * f (y + x) * χ₅ (B h (y + x)) = _
    simp only [a', P, Submodule.coe_add, add_assoc, map_add, AddChar.map_add_eq_mul,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.subtype_apply]
    ring
  simp_rw [he] at hδ'
  have ha' (h : V) : ‖a' h‖ ≤ 1 := by simpa only [a', norm_mul, norm_phase, mul_one] using ha h
  have hd := (pow_le_pow_left₀ hδ.le hδ' 4).trans
    (symmetry_density P a' (fun x : V => b (y + x)) (fun x : V => f (y + x))
      ha' (fun _ => hb _) (fun _ => hf _))
  refine ⟨R, codim_of_density R hδ hd, ?_⟩
  intro v w
  have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp w.property) (v : V)
  change B (v : V) (w : V) - B (w : V) (v : V) = 0 at h0
  exact sub_eq_zero.mp h0

open Classical in
/-- **Quadratic correlation from a bilinear-twisted trilinear average.** Let `E` be a finite
`𝔽₅`-vector space, `V ≤ E` a subspace, `B : V → E → 𝔽₅` bilinear, and `a : V → ℂ`,
`b f : E → ℂ` bounded by `1`. Write `e₅` for the standard additive character of `𝔽₅`. If
`0 < δ ≤ ‖𝔼_{h ∈ V, x ∈ E} a(h) b(x + h) f(x) e₅(B(h, x))‖`, then there are a subspace
`W ≤ E` with `codim W ≤ codim V + δ⁻²`, a point `y` and a function `q : E → 𝔽₅` whose third
differences vanish everywhere on `E` such that `‖𝔼_{x ∈ y + W} f(x) conj (e₅(q(x)))‖ ≥ δ²`.
The proof passes to the radical of the alternating part of `B` on `V`, where `B` is symmetric,
and applies the `U²` inverse theorem: steps 2 and 3 of §6 of Green and Tao
(arXiv:math/0503014). -/
public theorem exists_quadratic_correlation_of_bilinear (V : Submodule 𝔽 E)
    (B : V →ₗ[𝔽] E →ₗ[𝔽] 𝔽) (a : V → ℂ) (b f : E → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hc : δ ≤ ‖𝔼 h : V, 𝔼 x : E, a h * b (x + (h : E)) * f x * χ₅ (B h x)‖) :
    ∃ (W : Submodule 𝔽 E) (y : E) (q : E → 𝔽),
      (Module.finrank 𝔽 (E ⧸ W) : ℝ) ≤ Module.finrank 𝔽 (E ⧸ V) + (δ ^ 2)⁻¹ ∧
      (∀ x h₁ h₂ h₃, q (x + h₁ + h₂ + h₃) - q (x + h₁ + h₂) - q (x + h₁ + h₃) -
        q (x + h₂ + h₃) + q (x + h₁) + q (x + h₂) + q (x + h₃) - q x = 0) ∧
      δ ^ 2 ≤ ‖𝔼 x ∈ univ.filter (fun x => x - y ∈ W), f x * conj (χ₅ (q x))‖ := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨R, hdim, hs⟩ := exists_symmetric_restriction V B a b f ha hb hf hδ hc
  let i : R →ₗ[𝔽] E := V.subtype.comp R.subtype
  have hi : Function.Injective i := Subtype.coe_injective.comp Subtype.coe_injective
  let W := i.range
  have hdim' : Module.finrank 𝔽 (E ⧸ W) = Module.finrank 𝔽 (E ⧸ V) + Module.finrank 𝔽 (V ⧸ R) := by
    have hW := W.finrank_quotient_add_finrank
    have hV := V.finrank_quotient_add_finrank
    have hR := R.finrank_quotient_add_finrank
    have he : Module.finrank 𝔽 R = Module.finrank 𝔽 W := (LinearEquiv.ofInjective i hi).finrank_eq
    omega
  obtain ⟨π, hπ⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hπi (x : R) : π (i x) = x := LinearMap.congr_fun hπ x
  let T (h : V) (x : E) := a h * b (x + (h : E)) * f x * χ₅ (B h x)
  have ht : (𝔼 h : V, 𝔼 x : E, T h x) = 𝔼 h₀ : V, 𝔼 h : R, 𝔼 x : E, T (h₀ + h) x :=
    (expect_translate (fun h : R => (h : V)) fun h => 𝔼 x : E, T h x).symm
  obtain ⟨h₀, hh₀⟩ := norm_expect_exists (fun h₀ : V => 𝔼 h : R, 𝔼 x : E, T (h₀ + h) x)
  have hh : δ ≤ ‖𝔼 h : R, 𝔼 x : E, T (h₀ + h) x‖ := hc.trans (ht ▸ hh₀)
  have hxy : (𝔼 h : R, 𝔼 x : E, T (h₀ + h) x) =
      𝔼 y : E, 𝔼 h : R, 𝔼 x : R, T (h₀ + h) (y + i x) := by
    rw [Finset.expect_comm]
    calc
      _ = 𝔼 y : E, 𝔼 x : R, 𝔼 h : R, T (h₀ + h) (y + i x) :=
        (expect_translate i fun y => 𝔼 h : R, T (h₀ + h) y).symm
      _ = _ := Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  obtain ⟨y, hy⟩ := norm_expect_exists (fun y : E => 𝔼 h : R, 𝔼 x : R, T (h₀ + h) (y + i x))
  have hbig : δ ≤ ‖𝔼 h : R, 𝔼 x : R, T (h₀ + h) (y + i x)‖ := hh.trans (hxy ▸ hy)
  let P : R →ₗ[𝔽] R →ₗ[𝔽] 𝔽 :=
    { toFun := fun h => (B (h : V)).comp i
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r h; ext z; simp }
  let Q (x : R) := (3 : 𝔽) * P x x
  have hQ (x h : R) : P h x = Q (x + h) - Q x - Q h := by
    have hsym : P x h = P h x := hs x h
    dsimp only [Q]
    simp only [map_add, LinearMap.add_apply, hsym]
    have h3 := congrArg (fun r : 𝔽 => r * P h x) (show (3 : 𝔽) + 3 = 1 by decide)
    linear_combination -h3
  let a' (h : R) := a (h₀ + h) * χ₅ (B (h : V) y - Q h)
  let b' (x : R) := b (y + i x + (h₀ : E)) * χ₅ (Q x)
  let f' (x : R) := f (y + i x) * χ₅ (B h₀ (y + i x) - Q x)
  have hsplit (h x : R) : T (h₀ + h) (y + i x) = f' x * a' h * b' (x + h) := by
    have hphase : B (h₀ + h) (y + i x) =
        (B h₀ (y + i x) - Q x) + (B (h : V) y - Q h) + Q (x + h) := by
      simp only [map_add B, LinearMap.add_apply]
      rw [map_add (B (h : V))]
      change B h₀ (y + i x) + (B (h : V) y + P h x) = _
      rw [hQ]; ring
    have hi' (x : R) : i x = ((x : V) : E) := rfl
    change a (h₀ + h) * b (y + i x + (↑(h₀ + h) : E)) * f (y + i x) * χ₅ _ = _
    rw [hphase, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    simp only [f', a', b', map_add i, Submodule.coe_add, ← hi']
    rw [show y + i x + ((h₀ : E) + i h) = y + (i x + i h) + (h₀ : E) by abel]
    ring
  simp_rw [hsplit] at hbig
  rw [Finset.expect_comm] at hbig
  have haf (h : R) : ‖a' h‖ ≤ 1 := by simpa only [a', norm_mul, norm_phase, mul_one] using ha _
  have hbf (x : R) : ‖b' x‖ ≤ 1 := by simpa only [b', norm_mul, norm_phase, mul_one] using hb _
  have hff (x : R) : ‖f' x‖ ≤ 1 := by simpa only [f', norm_mul, norm_phase, mul_one] using hf _
  have hu : δ ≤ gowersNorm 2 f' := hbig.trans
    (norm_expect_add_trilinear_le_gowersNorm_two (card_coprime_two R) f' a' b' hff haf hbf)
  have hsquare : (𝔼 x : R, ‖f' x‖ ^ 2) ≤ 1 := by
    rw [← Fintype.expect_const (ι := R) (1 : ℝ)]
    exact Finset.expect_le_expect fun x _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hff x) 2
  obtain ⟨ψ, hψ⟩ := exists_character_correlation_of_le_gowersNorm_two f' hsquare hδ.le hu
  obtain ⟨e, he⟩ := exists_zmodFive_dual_equiv (E := R)
  let ℓ := e.symm ψ
  have hψ' (x : R) : ψ x = χ₅ (ℓ x) := by
    exact (congrArg (fun c : AddChar R ℂ => c x) (e.apply_symm_apply ψ).symm).trans (he _ _)
  let q (z : E) := Q (π (z - y)) + ℓ (π (z - y)) - B h₀ z
  refine ⟨W, y, q, ?_, ?_, ?_⟩
  · rw [hdim', Nat.cast_add]
    exact add_le_add le_rfl hdim
  · intro x h₁ h₂ h₃
    have hp (z t : E) : π (z + t - y) = π (z - y) + π t := by
      rw [show z + t - y = (z - y) + t by abel, map_add]
    simp only [q, Q, hp, map_add, LinearMap.add_apply]
    ring
  · refine hψ.trans (le_of_eq (congrArg norm ?_))
    refine Finset.expect_nbij (fun x : R => y + i x) ?_ ?_ ?_ ?_
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _, by
        rw [show y + i x - y = i x by abel]; exact LinearMap.mem_range_self i x⟩
    · intro x _
      have hz : π (y + i x - y) = x := by rw [show y + i x - y = i x by abel, hπi]
      simp only [f', hψ', q, hz, phase_sub, AddChar.map_add_eq_mul, map_mul, Complex.conj_conj]
      ring
    · intro x _ x' _ he
      exact hi (add_left_cancel he)
    · intro z hz
      obtain ⟨x, hx⟩ := (mem_filter.mp hz).2
      exact ⟨x, mem_univ _, by change y + i x = z; rw [hx]; abel⟩

end Integration

end MathlibExt.Combinatorics.Additive.GowersNorm
