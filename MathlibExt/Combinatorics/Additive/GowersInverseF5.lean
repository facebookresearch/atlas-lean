/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GowersNorm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import MathlibExt.Combinatorics.Additive.BalogSzemerediGowers
import MathlibExt.Combinatorics.Additive.GowersQuadraticPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse theorem for `U³` over `𝔽₅`

We follow Theorem 2.3(i), §§5–6, of Green and Tao, *An inverse theorem for the Gowers
`U³(G)` norm*, Proc. Edinb. Math. Soc. 51 (2008), 73–153 (arXiv:math/0503014).
Writing `a = η / 2`, we obtain an affine phase-derivative graph with growth parameter
`K = a⁻⁶⁰⁰⁰`. Linearization costs codimension at most `25 K⁶`, and the twisted trilinear
average is at least `a²⁵⁰⁰⁰`. Symmetrizing and using the `U²` inverse theorem gives correlation
at least `a⁵⁰⁰⁰⁰` at additional codimension at most `a⁻⁵⁰⁰⁰⁰`, within the stated bounds.
-/

open Finset
open scoped BigOperators ComplexConjugate Pointwise
open MathlibExt.Combinatorics.Additive.GowersNorm

namespace MathlibExt.Combinatorics.Additive.GowersUniformityWanted

local notation "𝔽" => ZMod 5
local notation "χ₅" => (ZMod.stdAddChar (N := 5))

private theorem shrink_power {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := pow_le_pow_of_le_one ha ha1 hmn

private theorem absorb_constant {a c : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 1 / 2)
    (m : ℕ) (hm : c ≤ (2 : ℝ) ^ m) : c * a ^ m ≤ 1 := by
  calc
    _ ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m :=
      mul_le_mul hm (pow_le_pow_left₀ ha ha₂ _) (pow_nonneg ha _) (by positivity)
    _ = 1 := by rw [← mul_pow, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_pow]

private theorem growth_from_energy {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {a N : ℝ} (ha : 0 < a) (ha₂ : a ≤ 1 / 2) (hN : 0 < N)
    (hl : a ^ 8 * N ≤ A.card) (hu : (A.card : ℝ) ≤ N)
    (he : a ^ 32 * N ^ 3 ≤ (A.addEnergy A : ℝ)) :
    ∃ U ⊆ A, U.Nonempty ∧ N ≤ (a ^ 6000)⁻¹ * U.card ∧
      ((9 • U - 8 • U).card : ℝ) ≤ (a ^ 6000)⁻¹ * N := by
  have ha1 : a ≤ 1 := by linarith
  let d := a ^ 33
  have hd : 0 < d := pow_pos ha _
  have hApos : 0 < (A.card : ℝ) := (by positivity : 0 < a ^ 8 * N).trans_le hl
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast hApos)
  have he' : 2 * d * (A.card : ℝ) ^ 3 ≤ (A.addEnergy A : ℝ) := by
    have htwo : 2 * d ≤ a ^ 32 := by
      rw [show d = a ^ 32 * a by rw [← pow_succ]]
      linarith only [mul_nonneg (pow_nonneg ha.le 32) (show 0 ≤ 1 - 2 * a by linarith)]
    exact (mul_le_mul htwo (pow_le_pow_left₀ hApos.le hu 3)
      (by positivity) (by positivity)).trans he
  obtain ⟨_, U, hUA, hsize, hdiff⟩ :=
    MathlibExt.Combinatorics.Additive.FreimanBSGWanted.exists_subset_card_sub_le_of_addEnergy
      A d hd hA he'
  have hUp : (0 : ℝ) < U.card := (by positivity : 0 < d * A.card / 2).trans_le hsize
  have hU : U.Nonempty := card_pos.mp (by exact_mod_cast hUp)
  have hlow : a ^ 42 * N ≤ U.card := by
    have hpow : a ^ 34 ≤ d / 2 := by
      rw [show a ^ 34 = d * a by rw [← pow_succ]]
      linarith only [mul_le_mul_of_nonneg_left ha₂ hd.le]
    rw [show (42 : ℕ) = 34 + 8 by decide, pow_add, mul_assoc]
    exact (mul_le_mul hpow hl (by positivity) (by positivity)).trans (by linarith only [hsize])
  have hUle : (U.card : ℝ) ≤ N := (Nat.cast_le.mpr (card_le_card hUA)).trans hu
  have hD : ((U - U).card : ℝ) / U.card ≤ (a ^ 341)⁻¹ := by
    rw [div_le_iff₀ hUp]
    have hA' : (A.card : ℝ) ≤ 2 / d * U.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith only [hsize]
    have hc : 2048 / d ^ 10 ≤ (a ^ 341)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hd 10), inv_mul_eq_div, le_div_iff₀ (pow_pos ha 341)]
      dsimp only [d]
      rw [← pow_mul, show (341 : ℕ) = 33 * 10 + 11 by decide, pow_add]
      have h2 := absorb_constant ha.le ha₂ 11 (show (2048 : ℝ) ≤ 2 ^ 11 by norm_num)
      linarith only [mul_le_mul_of_nonneg_left h2 (pow_nonneg ha.le (33 * 10))]
    calc
      _ ≤ 1024 * A.card / d ^ 9 := hdiff
      _ ≤ 1024 * (2 / d * U.card) / d ^ 9 := by gcongr
      _ = (2048 / d ^ 10) * U.card := by rw [pow_succ' d 9]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hUp.le
  refine ⟨U, hUA, hU, ?_, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ (pow_pos ha 6000), mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (shrink_power ha.le ha1 (by decide : 42 ≤ 6000)) hN.le).trans hlow
  · have hpr : ((9 • U - 8 • U).card : ℝ) ≤ (((U - U).card : ℝ) / U.card) ^ 17 * U.card := by
      have hn := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hU U 9 8
      simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast,
        Nat.reduceAdd] using (NNRat.cast_le (K := ℝ)).mpr hn
    calc
      _ ≤ _ := hpr
      _ ≤ ((a ^ 341)⁻¹) ^ 17 * N := by gcongr
      _ = (a ^ (341 * 17))⁻¹ * N := by rw [inv_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos ha _)
        (shrink_power ha.le ha1 (by decide : 341 * 17 ≤ 6000))) hN.le

private theorem phase_weight (z : ℂ) :
    ‖conj z / (‖z‖ : ℂ)‖ ≤ 1 ∧ conj z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have h0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  constructor
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ h0]

open Classical in
private theorem twisted_average {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Fintype E]
    (V : Submodule 𝔽 E) (T : Finset V) (M : V →ₗ[𝔽] Module.Dual 𝔽 E)
    (x₀ : E) (ξ₀ : Module.Dual 𝔽 E) (f : E → ℂ) {a : ℝ} (ha : 0 < a) (ha₂ : a ≤ 1 / 2)
    (hT : (Nat.card V : ℝ) ≤ 5 * ((a ^ 6000)⁻¹) ^ 4 * T.card)
    (hc : ∀ h ∈ T, a ^ 4 ≤ ‖𝔼 x,
      mulDeriv (x₀ + (h : E)) f x * conj (χ₅ ((ξ₀ + M h) x))‖) :
    ∃ w : V → ℂ, (∀ h, ‖w h‖ ≤ 1) ∧
      a ^ 25000 ≤ ‖𝔼 h : V, 𝔼 x : E, w h * conj (f (x + (h : E) + x₀)) *
        (f x * conj (χ₅ (ξ₀ x))) * χ₅ ((-M) h x)‖ := by
  classical
  let c (h : V) := 𝔼 x : E, mulDeriv (x₀ + (h : E)) f x * conj (χ₅ ((ξ₀ + M h) x))
  let w (h : V) := if h ∈ T then conj (c h) / (‖c h‖ : ℂ) else 0
  refine ⟨w, fun h => ?_, ?_⟩
  · dsimp only [w]; split_ifs
    · exact (phase_weight _).1
    · simp
  have he : (𝔼 h : V, 𝔼 x : E, w h * conj (f (x + (h : E) + x₀)) *
      (f x * conj (χ₅ (ξ₀ x))) * χ₅ ((-M) h x)) = 𝔼 h : V, w h * c h := by
    refine expect_congr rfl fun h _ => ?_
    rw [Finset.mul_expect]
    refine expect_congr rfl fun x _ => ?_
    simp only [mulDeriv, LinearMap.add_apply, LinearMap.neg_apply, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, map_mul]
    rw [show x + (x₀ + (h : E)) = x + h + x₀ by abel]
    ring
  have hterm (h : V) : w h * c h = (↑(if h ∈ T then ‖c h‖ else 0) : ℂ) := by
    by_cases hh : h ∈ T
    · simpa only [w, ite_eq_left hh] using (phase_weight (c h)).2
    · simp [w, hh]
  rw [he, show (𝔼 h : V, w h * c h) = ((𝔼 h : V, if h ∈ T then ‖c h‖ else 0 : ℝ) : ℂ) by
    rw [Complex.ofReal_expect]; exact expect_congr rfl fun h _ => hterm h,
    Complex.norm_real, Real.norm_of_nonneg (expect_nonneg fun h _ => by split_ifs <;> positivity)]
  have hD : a ^ 24003 ≤ T.card / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have ht : (Fintype.card V : ℝ) ≤ 5 * (a ^ 24000)⁻¹ * T.card := by
      simpa only [Nat.card_eq_fintype_card, inv_pow, ← pow_mul] using hT
    calc
      _ ≤ a ^ 24003 * (5 * (a ^ 24000)⁻¹ * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (5 * a ^ 3) * T.card := by
        rw [show (24003 : ℕ) = 24000 + 3 by decide, pow_add]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _)
        (absorb_constant ha.le ha₂ 3 (show (5 : ℝ) ≤ 2 ^ 3 by norm_num))
  calc
    _ ≤ a ^ 24007 := shrink_power ha.le (by linarith) (by decide)
    _ = a ^ 4 * a ^ 24003 := by rw [← pow_add]
    _ ≤ a ^ 4 * (T.card / (Fintype.card V : ℝ)) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = 𝔼 h : V, if h ∈ T then a ^ 4 else 0 := by
      rw [Fintype.expect_eq_sum_div_card, ← sum_filter, Finset.filter_univ_mem,
        sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := expect_le_expect fun h _ => by
      split_ifs with hh
      · exact hc h hh
      · exact le_rfl

private theorem final_codimension_bound {a : ℝ} (ha : 0 < a) (ha₂ : a ≤ 1 / 2) :
    25 * ((a ^ 6000)⁻¹) ^ 6 + ((a ^ 25000) ^ 2)⁻¹ ≤ (a ^ (2 ^ 16 : ℕ))⁻¹ := by
  have ha₁ : a ≤ 1 := by linarith
  have h25 : (25 : ℝ) ≤ (a ^ 14000)⁻¹ := by
    apply (le_inv_comm₀ (by norm_num) (pow_pos ha _)).mpr
    rw [← one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 25)]
    have hc : (25 : ℝ) * a ^ 5 ≤ 1 :=
      absorb_constant ha.le ha₂ 5 (show (25 : ℝ) ≤ 2 ^ 5 by norm_num)
    exact (mul_le_mul_of_nonneg_right
      (shrink_power ha.le ha₁ (by decide : 5 ≤ 14000)) (by norm_num : (0 : ℝ) ≤ 25)).trans
      (by simpa only [mul_comm] using hc)
  have hsmall : 25 * ((a ^ 6000)⁻¹) ^ 6 ≤ (a ^ 50000)⁻¹ := by
    calc
      _ = 25 * (a ^ (6000 * 6))⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ (a ^ 14000)⁻¹ * (a ^ (6000 * 6))⁻¹ :=
        mul_le_mul_of_nonneg_right h25 (by positivity)
      _ = _ := by rw [← mul_inv, ← pow_add]
  have hlarge : ((a ^ 25000) ^ 2)⁻¹ = (a ^ 50000)⁻¹ := by rw [← pow_mul]
  have htwo : (2 : ℝ) ≤ a⁻¹ :=
    (le_inv_comm₀ (by norm_num) ha).mpr (by simpa only [one_div] using ha₂)
  calc
    _ ≤ (a ^ 50000)⁻¹ + (a ^ 50000)⁻¹ := add_le_add hsmall hlarge.le
    _ = 2 * (a ^ 50000)⁻¹ := (two_mul _).symm
    _ ≤ a⁻¹ * (a ^ 50000)⁻¹ := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = (a ^ 50001)⁻¹ := by rw [← mul_inv, ← pow_succ']
    _ ≤ _ := inv_anti₀ (pow_pos ha _) (shrink_power ha.le ha₁ (by decide))

open Classical in
/-- **Inverse theorem for the `U³` norm over `𝔽₅ⁿ`.** Let `f : 𝔽₅ⁿ → ℂ` be bounded by `1` and
let `0 < η ≤ 1` with `‖f‖_{U³} ≥ η`. Then there are a subspace `W` of codimension at most
`(2/η)^C`, a point `y` and a function `φ : 𝔽₅ⁿ → ℝ/ℤ` that is a quadratic phase locally on
`y + W` (its third differences `(h₁·∇)(h₂·∇)(h₃·∇)φ(x)` vanish whenever the cube
`(x + ω · h)_{ω ∈ {0,1}³}` lies in `y + W`, that is, whenever `x ∈ y + W` and
`h₁, h₂, h₃ ∈ W`) such that `|𝔼_{x ∈ y + W} f(x) e(-φ(x))| ≥ (η/2)^C`, with `C = 2^16`.
This is the "in particular" form of Theorem 2.3(i) of Green and Tao [GT08]: there the
conclusion is `‖f‖_{u³(y + W)} ≥ (η/2)^C`, a supremum over the local quadratic phases of their
Definition 2.1; the supremum is attained because it is that of a continuous function on a
compact set, so the two forms are equivalent. -/
public theorem u3_inverse_F5 (n : ℕ) (f : (Fin n → ZMod 5) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hU : η ≤ gowersNorm 3 f) :
    ∃ (W : Submodule (ZMod 5) (Fin n → ZMod 5)) (y : Fin n → ZMod 5)
      (φ : (Fin n → ZMod 5) → UnitAddCircle),
      (Module.finrank (ZMod 5) ((Fin n → ZMod 5) ⧸ W) : ℝ) ≤ (2 / η) ^ (2 ^ 16 : ℕ) ∧
      (∀ x h₁ h₂ h₃, x - y ∈ W → h₁ ∈ W → h₂ ∈ W → h₃ ∈ W →
        φ (x + h₁ + h₂ + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) - φ (x + h₂ + h₃) +
          φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ x = 0) ∧
      (η / 2) ^ (2 ^ 16 : ℕ) ≤
        ‖𝔼 x ∈ univ.filter (fun x => x - y ∈ W),
          f x * conj ((AddCircle.toCircle (φ x) : Circle) : ℂ)‖ := by
  classical
  let E := Fin n → 𝔽
  let a := η / 2
  have ha : 0 < a := half_pos hη
  have ha₂ : a ≤ 1 / 2 := by dsimp [a]; linarith
  have ha₁ : a ≤ 1 := by linarith
  have h2a : 2 * a ≤ gowersNorm 3 f := by dsimp [a]; linarith only [hU]
  have hodd : (Fintype.card E).Coprime 2 := by
    change (Fintype.card (Fin n → 𝔽)).Coprime 2
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.Coprime.pow_left _ (by decide)
  have hdual : ∃ e : Module.Dual 𝔽 E ≃+ AddChar E ℂ,
      ∀ p x, e p x = χ₅ (p x) := exists_zmodFive_dual_equiv
  rcases hdual with ⟨e, he⟩
  obtain ⟨H, ξ, hcorr, hHcard, henergy⟩ := exists_phase_derivative_graph e hodd f hf ha h2a
  let A := H.image (fun h => (h, ξ h))
  have hcard : A.card = H.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hN : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAlower : a ^ 8 * (Fintype.card E : ℝ) ≤ A.card := by rw [hcard]; exact hHcard
  have hAupper : (A.card : ℝ) ≤ Fintype.card E := by
    rw [hcard]
    exact Nat.cast_le.mpr (card_le_univ H)
  have hAe : a ^ 32 * (Fintype.card E : ℝ) ^ 3 ≤ (A.addEnergy A : ℝ) := henergy
  obtain ⟨U, hUA, hUn, hUvol, hUsmall⟩ :=
    growth_from_energy (N := (Fintype.card E : ℝ)) A ha ha₂ hN hAlower hAupper hAe
  have hA (z : E × Module.Dual 𝔽 E) : z ∈ A ↔ z.1 ∈ H ∧ z.2 = ξ z.1 := by
    obtain ⟨x, u⟩ := z
    simp [A, Prod.ext_iff, eq_comm (a := u)]
  have hUinj : Set.InjOn Prod.fst (U : Set (E × Module.Dual 𝔽 E)) := by
    intro z hz z' hz' h
    exact Prod.ext h (((hA _).mp (hUA hz)).2.trans
      ((congrArg ξ h).trans ((hA _).mp (hUA hz')).2.symm))
  obtain ⟨V, M, ⟨x₀, ξ₀⟩, T, hVdim, hTcard, hMatch⟩ :=
    exists_affine_agreement_of_small_growth U hUn hUinj (inv_pos.mpr (pow_pos ha _)) hUvol hUsmall
  have hc (h : V) (hh : h ∈ T) : a ^ 4 ≤ ‖𝔼 x,
      mulDeriv (x₀ + (h : E)) f x * conj (χ₅ ((ξ₀ + M h) x))‖ := by
    have hmatch : (x₀ + (h : E)) ∈ H ∧ ξ₀ + M h = ξ (x₀ + (h : E)) :=
      (hA _).mp (hUA (hMatch h hh))
    simpa only [hmatch.2, he] using hcorr _ hmatch.1
  obtain ⟨w, hw, htr⟩ := twisted_average V T M x₀ ξ₀ f ha ha₂ hTcard hc
  let g (x : E) := f x * conj (χ₅ (ξ₀ x))
  let b (x : E) := conj (f (x + x₀))
  have hg (x : E) : ‖g x‖ ≤ 1 := by
    simpa only [g, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one] using hf x
  have hb (x : E) : ‖b x‖ ≤ 1 := by simpa only [b, Complex.norm_conj] using hf (x + x₀)
  obtain ⟨W, y, q, hWdim, hq, hW⟩ := exists_quadratic_correlation_of_bilinear V (-M) w b g
    hw hb hg (pow_pos ha 25000) htr
  let φ (x : E) := ZMod.toAddCircle (q x + ξ₀ x)
  refine ⟨W, y, φ, ?_, ?_, ?_⟩
  · have hbound := hWdim.trans (add_le_add hVdim le_rfl)
    have hinv : a⁻¹ = 2 / η := by dsimp only [a]; rw [inv_div]
    have hfinal := hbound.trans (final_codimension_bound ha ha₂)
    rw [← inv_pow, hinv] at hfinal
    exact hfinal
  · intro x h₁ h₂ h₃ _ _ _ _
    simp only [φ, ← map_sub, ← map_add]
    rw [← map_zero (ZMod.toAddCircle (N := 5))]
    apply congrArg (ZMod.toAddCircle (N := 5))
    simp only [map_add]
    linear_combination hq x h₁ h₂ h₃
  · have hφ (x : E) : f x * conj ((AddCircle.toCircle (φ x) : Circle) : ℂ) =
        g x * conj (χ₅ (q x)) := by
      change f x * conj (χ₅ (q x + ξ₀ x)) = _
      simp only [g, AddChar.map_add_eq_mul, map_mul]
      ring
    simp only [hφ]
    exact (shrink_power ha.le ha₁ (by decide : 25000 * 2 ≤ 2 ^ 16)).trans (by
      rwa [pow_mul])

end MathlibExt.Combinatorics.Additive.GowersUniformityWanted
