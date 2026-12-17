/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GowersNorm
public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive energy of phase derivatives

The energy estimate in Proposition 5.1 of Green and Tao, *An inverse theorem for the Gowers
`U³(G)` norm*, arXiv:math/0503014. For odd-order groups the two Cauchy–Schwarz steps can also
be taken together using the three-term progression bound after a change of variables.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace MathlibExt.Combinatorics.Additive.GowersNorm

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem norm_power (d : ℕ) (f : G → ℂ) :
    gowersNorm d f ^ (2 ^ d : ℕ) = ‖gowersPow d f‖ := by
  unfold gowersNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private theorem expect_fourth_power_derivative (f : G → ℂ) :
    (𝔼 h, gowersNorm 2 (mulDeriv h f) ^ 4) = gowersNorm 3 f ^ 8 := by
  have hn2 (g : G → ℂ) : gowersNorm 2 g ^ 4 = (gowersPow 2 g).re :=
    (norm_power 2 g).trans (norm_gowersPow_succ 1 g)
  have hn3 : gowersNorm 3 f ^ 8 = (gowersPow 3 f).re :=
    (norm_power 3 f).trans (norm_gowersPow_succ 2 f)
  simp_rw [hn2, hn3]
  have hc : gowersPow 3 f = ((𝔼 h, (gowersPow 2 (mulDeriv h f)).re : ℝ) : ℂ) := by
    rw [gowersPow_succ, Complex.ofReal_expect]
    exact Finset.expect_congr rfl (fun h _ => (sq_norm_gowersPow_le_and_real 1 _).2)
  rw [hc, Complex.ofReal_re]

omit [Fintype G] in
private theorem norm_mulDeriv_le_one (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h x : G) :
    ‖mulDeriv h f x‖ ≤ 1 := by
  rw [mulDeriv, norm_mul, Complex.norm_conj]
  simpa using mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

/-- A `1`-bounded function has a choice of character for each multiplicative derivative such
that the mean of the squared Fourier correlations dominates `‖f‖_{U³}⁸`. This is the first
step of Green and Tao's Proposition 5.1 (arXiv:math/0503014). -/
public theorem exists_derivative_character_family (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ ψ : G → AddChar G ℂ,
      gowersNorm 3 f ^ 8 ≤ 𝔼 h, ‖𝔼 x, mulDeriv h f x * conj (ψ h x)‖ ^ 2 := by
  classical
  have hsq (h : G) : (𝔼 x, ‖mulDeriv h f x‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ 𝔼 _ : G, (1 : ℝ) ^ 2 := Finset.expect_le_expect fun x _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_mulDeriv_le_one f hf h x) 2
      _ = 1 := by simp
  have hs (h : G) : ∃ χ : AddChar G ℂ,
      gowersNorm 2 (mulDeriv h f) ^ 2 ≤ ‖𝔼 x, mulDeriv h f x * conj (χ x)‖ :=
    exists_character_correlation_of_le_gowersNorm_two (mulDeriv h f) (hsq h)
      (gowersNorm_nonneg 2 _) le_rfl
  choose ψ hψ using hs
  refine ⟨ψ, ?_⟩
  rw [← expect_fourth_power_derivative]
  refine Finset.expect_le_expect fun h _ => ?_
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (hψ h) 2

private theorem conj_expect {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    conj (𝔼 i, a i) = 𝔼 i, conj (a i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

private theorem sq_expect_le_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    (𝔼 i, a i) ^ 2 ≤ 𝔼 i, a i ^ 2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq univ a (fun _ => (1 : ℝ))

private theorem sq_norm_expect_shift (a : G → ℂ) :
    ((‖𝔼 x, a x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x, 𝔼 k, a x * conj (a (x + k)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_expect, Fintype.expect_mul_expect]
  exact Finset.expect_congr rfl fun x _ =>
    (Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm

private theorem le_one_corr (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h : G) (χ : AddChar G ℂ) :
    ‖𝔼 x, mulDeriv h f x * conj (χ x)‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le univ_nonempty fun x _ => ?_)
  simpa only [norm_mul, Complex.norm_conj, χ.norm_apply, mul_one] using
    norm_mulDeriv_le_one f hf h x

/-- **Trilinear average bounded by the `U²` norm.** Let `G` be a finite abelian group of odd
order and let `a b c : G → ℂ` be bounded by `1`. Then
`‖𝔼_{h, x} a(h) b(x) c(h + x)‖ ≤ ‖a‖_{U²}`. This is `norm_apCountThree_le_gowersNorm_two`
after the substitution `x = h + 2r`, a bijection because `|G|` is odd. -/
public theorem norm_expect_add_trilinear_le_gowersNorm_two (hG : (Fintype.card G).Coprime 2)
    (a b c : G → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1) :
    ‖𝔼 h, 𝔼 x, a h * b x * c (h + x)‖ ≤ gowersNorm 2 a := by
  let e : Multiplicative G ≃ Multiplicative G := powCoprime (n := 2) (by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] using hG)
  have htriangle : apCountThree a (fun y => c (2 • y)) b = 𝔼 h, 𝔼 x, a h * b x * c (h + x) := by
    unfold apCountThree
    refine Finset.expect_congr rfl fun h _ => ?_
    let E : G ≃ G := (show G ≃ G from e).trans (Equiv.addLeft h)
    refine Fintype.expect_equiv E _ _ fun r => ?_
    change a h * c (2 • (h + r)) * b (h + 2 • r) =
      a h * b (h + 2 • r) * c (h + (h + 2 • r))
    rw [show 2 • (h + r) = h + (h + 2 • r) by abel]
    ring
  rw [← htriangle]
  exact (norm_apCountThree_le_gowersNorm_two hG a _ b ha (fun x => hc (2 • x)) hb).1

open Classical in
private noncomputable def phaseBand (H : Finset G) (ψ : G → AddChar G ℂ) (k h : G) : ℂ :=
  if h ∈ H then ψ h k else 0

omit [Fintype G] in
private theorem norm_phaseBand_le_one [Finite G] (H : Finset G) (ψ : G → AddChar G ℂ) (k h : G) :
    ‖phaseBand H ψ k h‖ ≤ 1 := by
  classical
  by_cases hh : h ∈ H <;> simp [phaseBand, hh, AddChar.norm_apply]

open Classical in
private theorem band_sq_correlation [DecidableEq G] (f : G → ℂ) (H : Finset G)
    (ψ : G → AddChar G ℂ) :
    (𝔼 h, if h ∈ H then ((‖𝔼 x, mulDeriv h f x * conj (ψ h x)‖ ^ 2 : ℝ) : ℂ) else 0) =
      𝔼 k, 𝔼 h, 𝔼 x, phaseBand H ψ k h * mulDeriv k f x * conj (mulDeriv k f (h + x)) := by
  classical
  have hterm (h : G) :
      (if h ∈ H then ((‖𝔼 x, mulDeriv h f x * conj (ψ h x)‖ ^ 2 : ℝ) : ℂ) else 0) =
        𝔼 k, 𝔼 x, phaseBand H ψ k h * mulDeriv k f x * conj (mulDeriv k f (h + x)) := by
    by_cases hh : h ∈ H
    · rw [ite_eq_left hh, sq_norm_expect_shift, Finset.expect_comm]
      refine Finset.expect_congr rfl fun k _ => Finset.expect_congr rfl fun x _ => ?_
      simp only [phaseBand, ite_eq_left hh, mulDeriv, map_mul, Complex.conj_conj,
        AddChar.map_add_eq_mul]
      rw [show x + k + h = h + x + k by abel, add_comm x h]
      have hunit : conj (ψ h x) * ψ h x = 1 := by
        rw [Complex.conj_mul', AddChar.norm_apply, Complex.ofReal_one, one_pow]
      calc
        _ = (conj (ψ h x) * ψ h x) *
            (ψ h k * (f x * conj (f (x + k))) * (conj (f (h + x)) * f (h + x + k))) := by ring
        _ = _ := by rw [hunit, one_mul]
    · simp [phaseBand, hh]
  simp_rw [hterm]
  exact Finset.expect_comm _ _ _

open Classical in
private theorem band_sq_correlation_pow_four [DecidableEq G] (hG : (Fintype.card G).Coprime 2)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset G) (ψ : G → AddChar G ℂ) :
    (𝔼 h, if h ∈ H then ‖𝔼 x, mulDeriv h f x * conj (ψ h x)‖ ^ 2 else 0) ^ 4 ≤
      𝔼 k, (gowersPow 2 (phaseBand H ψ k)).re := by
  classical
  let t : G → ℝ := fun h => if h ∈ H then ‖𝔼 x, mulDeriv h f x * conj (ψ h x)‖ ^ 2 else 0
  let u : G → ℝ := fun k => gowersNorm 2 (phaseBand H ψ k)
  let v : G → ℂ := fun k => 𝔼 h, 𝔼 x,
    phaseBand H ψ k h * mulDeriv k f x * conj (mulDeriv k f (h + x))
  have ht : 0 ≤ 𝔼 h, t h := Finset.expect_nonneg fun h _ => by dsimp [t]; split_ifs <;> positivity
  have heq : ((𝔼 h, t h : ℝ) : ℂ) = 𝔼 k, v k := by
    rw [Complex.ofReal_expect]
    simpa only [t, apply_ite Complex.ofReal, Complex.ofReal_zero, v] using band_sq_correlation f H ψ
  have hl : (𝔼 h, t h) ≤ 𝔼 k, u k := by
    calc
      _ = ‖((𝔼 h, t h : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ht]
      _ = ‖𝔼 k, v k‖ := congrArg norm heq
      _ ≤ 𝔼 k, ‖v k‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ _ := Finset.expect_le_expect fun k _ => norm_expect_add_trilinear_le_gowersNorm_two hG
        (phaseBand H ψ k)
        (mulDeriv k f) (fun x => conj (mulDeriv k f x))
        (norm_phaseBand_le_one H ψ k) (norm_mulDeriv_le_one f hf k)
        (fun x => by simpa only [Complex.norm_conj] using norm_mulDeriv_le_one f hf k x)
  change (𝔼 h, t h) ^ 4 ≤ _
  calc
    _ ≤ (𝔼 k, u k) ^ 4 := pow_le_pow_left₀ ht hl _
    _ = ((𝔼 k, u k) ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 k, u k ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_expect_le_expect_sq u) _
    _ ≤ 𝔼 k, (u k ^ 2) ^ 2 := sq_expect_le_expect_sq _
    _ = _ := by
      refine Finset.expect_congr rfl fun k _ => ?_
      rw [← pow_mul]
      exact (norm_power 2 _).trans (norm_gowersPow_succ 1 _)

open Classical in
private def phaseParallelogram {B : Type*} [AddCommGroup B] (H : Finset G) (ξ : G → B)
    (h a b : G) : Prop :=
  h ∈ H ∧ h + a ∈ H ∧ h + b ∈ H ∧ h + a + b ∈ H ∧
    ξ h + ξ (h + a + b) = ξ (h + a) + ξ (h + b)

open Classical in
private theorem energy_eq_card_parallelograms {B : Type*} [AddCommGroup B]
    [DecidableEq G] [DecidableEq B]
    (H : Finset G) (ξ : G → B) :
    let A := H.image (fun h => (h, ξ h))
    A.addEnergy A = ((univ : Finset (G × G × G)).filter
      (fun p => phaseParallelogram H ξ p.1 p.2.1 p.2.2)).card := by
  classical
  let mk : G → G × B := fun h => (h, ξ h)
  let A := H.image mk
  let T := (univ : Finset (G × G × G)).filter
    (fun p => phaseParallelogram H ξ p.1 p.2.1 p.2.2)
  let Q := ((A ×ˢ A) ×ˢ A ×ˢ A).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)
  have hmem {z : G × B} : z ∈ A ↔ z.1 ∈ H ∧ z.2 = ξ z.1 := by
    rcases z with ⟨h, u⟩
    simp [A, mk, Prod.ext_iff, eq_comm (a := u)]
  let toQuad (p : G × G × G) : ((G × B) × (G × B)) × (G × B) × (G × B) :=
    ((mk p.1, mk (p.1 + p.2.1 + p.2.2)), mk (p.1 + p.2.1), mk (p.1 + p.2.2))
  let back (q : ((G × B) × (G × B)) × (G × B) × (G × B)) : G × G × G :=
    (q.1.1.1, q.2.1.1 - q.1.1.1, q.2.2.1 - q.1.1.1)
  suffices h : T.card = Q.card by
    simpa only [T, Q, A, mk, Finset.addEnergy_eq_card_filter] using h.symm
  refine Finset.card_nbij toQuad ?_ ?_ ?_
  · rintro ⟨h, a, b⟩ hp
    obtain ⟨hh, ha, hb, hab, he⟩ := (Finset.mem_filter.mp hp).2
    have hm (x : G) (hx : x ∈ H) : mk x ∈ A := mem_image_of_mem mk hx
    have he' : mk h + mk (h + a + b) = mk (h + a) + mk (h + b) :=
      Prod.ext (by dsimp [mk]; abel) he
    exact Finset.mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hm _ hh, hm _ hab⟩,
        mem_product.mpr ⟨hm _ ha, hm _ hb⟩⟩, he'⟩
  · intro p _ p' _ h
    have hback (q : G × G × G) : back (toQuad q) = q := by
      rcases q with ⟨h, a, b⟩
      simp [back, toQuad, mk, add_comm h]
    simpa only [hback] using congrArg back h
  · rintro ⟨⟨⟨h, u⟩, ⟨l, v⟩⟩, ⟨j, w⟩, ⟨k, t⟩⟩ hq
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hq
    rcases mem_product.mp hm with ⟨hm₁, hm₂⟩
    rcases mem_product.mp hm₁ with ⟨hh, hl⟩
    rcases mem_product.mp hm₂ with ⟨hj, hk⟩
    have hhu := (hmem (z := (h, u))).mp hh
    have hlv := (hmem (z := (l, v))).mp hl
    have hjw := (hmem (z := (j, w))).mp hj
    have hkt := (hmem (z := (k, t))).mp hk
    change h ∈ H ∧ u = ξ h at hhu
    change l ∈ H ∧ v = ξ l at hlv
    change j ∈ H ∧ w = ξ j at hjw
    change k ∈ H ∧ t = ξ k at hkt
    obtain ⟨hh', rfl⟩ := hhu
    obtain ⟨hl', rfl⟩ := hlv
    obtain ⟨hj', rfl⟩ := hjw
    obtain ⟨hk', rfl⟩ := hkt
    have hsum : h + l = j + k := congrArg Prod.fst he
    have hξ : ξ h + ξ l = ξ j + ξ k := congrArg Prod.snd he
    have h₁ : h + (j - h) = j := by abel
    have h₂ : h + (k - h) = k := by abel
    have h₃ : h + (j - h) + (k - h) = l := by rw [h₁, ← add_sub_assoc, ← hsum]; abel
    refine ⟨(h, j - h, k - h), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change phaseParallelogram H ξ h (j - h) (k - h)
      unfold phaseParallelogram
      rw [h₃, h₁, h₂]
      exact ⟨hh', hj', hk', hl', hξ⟩
    · change ((mk h, mk (h + (j - h) + (k - h))), mk (h + (j - h)), mk (h + (k - h))) = _
      rw [h₃, h₁, h₂]

open Classical in
private theorem expect_phaseBand_cube {B : Type*} [AddCommGroup B] (e : B ≃+ AddChar G ℂ)
    (H : Finset G) (ξ : G → B) (h a b : G) :
    (𝔼 k, phaseBand H (e ∘ ξ) k h * conj (phaseBand H (e ∘ ξ) k (h + a)) *
      conj (phaseBand H (e ∘ ξ) k (h + b)) * phaseBand H (e ∘ ξ) k (h + a + b)) =
      if phaseParallelogram H ξ h a b then 1 else 0 := by
  by_cases hh : h ∈ H <;> by_cases ha : h + a ∈ H <;> by_cases hb : h + b ∈ H <;>
    by_cases hab : h + a + b ∈ H <;>
    simp only [phaseBand, Function.comp_apply, phaseParallelogram, hh, ha, hb, hab, ite_true,
      ite_false, map_zero, zero_mul, mul_zero, false_and, and_false, true_and, Fintype.expect_const]
  let χ := e (ξ h + ξ (h + a + b) - (ξ (h + a) + ξ (h + b)))
  have hχ : (χ = 0) ↔ ξ h + ξ (h + a + b) = ξ (h + a) + ξ (h + b) := by
    rw [← map_zero e, e.injective.eq_iff, sub_eq_zero]
  rw [← hχ, ← AddChar.expect_eq_ite]
  apply Finset.expect_congr rfl
  intro k _
  simp only [χ, map_sub, map_add, AddChar.sub_apply, AddChar.add_apply, AddChar.map_neg_eq_conj,
    map_mul]
  ring

open Classical in
private theorem expect_gowersPow_two_phaseBand {B : Type*} [AddCommGroup B]
    [DecidableEq G] [DecidableEq B]
    (e : B ≃+ AddChar G ℂ) (H : Finset G) (ξ : G → B) :
    let A := H.image (fun h => (h, ξ h))
    (𝔼 k, (gowersPow 2 (phaseBand H (e ∘ ξ) k)).re) =
      (A.addEnergy A : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  classical
  have h : (𝔼 k : G, 𝔼 h : G, 𝔼 a : G, 𝔼 b : G, phaseBand H (e ∘ ξ) k h *
      conj (phaseBand H (e ∘ ξ) k (h + a)) * conj (phaseBand H (e ∘ ξ) k (h + b)) *
      phaseBand H (e ∘ ξ) k (h + a + b)) =
      𝔼 p : G × G × G, if phaseParallelogram H ξ p.1 p.2.1 p.2.2 then 1 else 0 := by
    rw [Finset.expect_comm]
    refine (Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _).trans ?_
    refine (Finset.expect_congr rfl fun x _ =>
      Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _).trans ?_
    simp_rw [expect_phaseBand_cube, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
      Fintype.sum_prod_type, ← Finset.sum_div]
    push_cast
    ring
  intro A
  have hsum : (𝔼 k, gowersPow 2 (phaseBand H (e ∘ ξ) k)) =
      ((A.addEnergy A : ℂ) / (Fintype.card G : ℂ) ^ 3) := by
    simp_rw [gowersPow_two]
    rw [h, Fintype.expect_eq_sum_div_card, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_prod,
      show (univ.filter _).card = A.addEnergy A from (energy_eq_card_parallelograms H ξ).symm]
    push_cast
    ring
  have hreal : (𝔼 k, gowersPow 2 (phaseBand H (e ∘ ξ) k)) =
      ((𝔼 k, (gowersPow 2 (phaseBand H (e ∘ ξ) k)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun k _ => (sq_norm_gowersPow_le_and_real 1 _).2
  rw [hreal, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div] at hsum
  exact Complex.ofReal_injective hsum

open Classical in
/-- **Phase-derivative graph with large additive energy.** Let `G` be a finite abelian group of
odd order, let `e : B ≃+ AddChar G ℂ` identify the characters of `G` with an additive group `B`,
let `f : G → ℂ` be bounded by `1`, and let `0 < a` with `2a ≤ ‖f‖_{U³}`. Then there are a set
`H ⊆ G` with `|H| ≥ a⁸ |G|` and frequencies `ξ : G → B` such that
`‖𝔼_x f(x) conj f(x + h) conj (e (ξ h) x)‖ ≥ a⁴` for every `h ∈ H`, and the graph
`{(h, ξ h) : h ∈ H} ⊆ G × B` has additive energy at least `a³² |G|³`. Adapted from
Proposition 5.1 of Green and Tao (arXiv:math/0503014), with `a = η / 2`: theirs holds in every
finite abelian group with energy `2⁻⁸ η⁶⁴ |G|³`; for odd order the three-term progression bound
replaces their two Cauchy–Schwarz steps. -/
public theorem exists_phase_derivative_graph {B : Type*} [AddCommGroup B]
    [DecidableEq G] [DecidableEq B]
    (e : B ≃+ AddChar G ℂ) (hG : (Fintype.card G).Coprime 2)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hU : 2 * a ≤ gowersNorm 3 f) :
    ∃ (H : Finset G) (ξ : G → B),
      (∀ h ∈ H, a ^ 4 ≤ ‖𝔼 x, mulDeriv h f x * conj (e (ξ h) x)‖) ∧
      a ^ 8 * (Fintype.card G : ℝ) ≤ H.card ∧
      let A := H.image (fun h => (h, ξ h))
      a ^ 32 * (Fintype.card G : ℝ) ^ 3 ≤ (A.addEnergy A : ℝ) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_derivative_character_family f hf
  let ξ : G → B := fun h => e.symm (ψ h)
  have he : e ∘ ξ = ψ := by ext h : 1; exact e.apply_symm_apply (ψ h)
  let c : G → ℝ := fun h => ‖𝔼 x, mulDeriv h f x * conj (ψ h x)‖
  let H : Finset G := univ.filter fun h => a ^ 4 ≤ c h
  let t : G → ℝ := fun h => if h ∈ H then c h ^ 2 else 0
  have hc (h : G) : c h ^ 2 ≤ t h + a ^ 8 := by
    by_cases hh : h ∈ H
    · dsimp only [t]; rw [ite_eq_left hh]; exact le_add_of_nonneg_right (pow_nonneg ha.le 8)
    · have hlt : c h < a ^ 4 := lt_of_not_ge fun h' => hh (mem_filter.mpr ⟨mem_univ h, h'⟩)
      dsimp only [t]; rw [ite_eq_right hh, zero_add, show (8 : ℕ) = 4 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  have hc' : (𝔼 h, c h ^ 2) ≤ (𝔼 h, t h) + a ^ 8 := by
    rw [← Fintype.expect_const (ι := G) (a ^ 8), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun h _ => hc h
  have ht : a ^ 8 ≤ 𝔼 h, t h := by
    have hu := (pow_le_pow_left₀ (show 0 ≤ 2 * a by positivity) hU 8).trans (hψ.trans hc')
    rw [mul_pow] at hu
    norm_num only [Nat.reducePow] at hu
    linarith only [hu, pow_nonneg ha.le 8]
  have hCard : a ^ 8 * (Fintype.card G : ℝ) ≤ H.card := by
    have hle : (𝔼 h, t h) ≤ 𝔼 h, if h ∈ H then (1 : ℝ) else 0 := by
      refine expect_le_expect fun h _ => ?_
      dsimp only [t]; split_ifs
      · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (le_one_corr f hf h (ψ h)) 2
      · exact le_rfl
    have hdens : (𝔼 h, if h ∈ H then (1 : ℝ) else 0) = H.card / (Fintype.card G : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter]
      simp
    exact (le_div_iff₀ (by positivity : 0 < (Fintype.card G : ℝ))).mp
      (ht.trans (hle.trans_eq hdens))
  refine ⟨H, ξ, fun h hh => ?_, hCard, ?_⟩
  · change a ^ 4 ≤ ‖𝔼 x, mulDeriv h f x * conj ((e ∘ ξ) h x)‖
    rw [he]
    exact (mem_filter.mp hh).2
  · have h4 := (pow_le_pow_left₀ (pow_nonneg ha.le 8) ht 4).trans
      (band_sq_correlation_pow_four hG f hf H ψ)
    rw [← pow_mul, ← he, expect_gowersPow_two_phaseBand e H ξ] at h4
    exact (le_div_iff₀ (by positivity : 0 < (Fintype.card G : ℝ) ^ 3)).mp h4

end MathlibExt.Combinatorics.Additive.GowersNorm
