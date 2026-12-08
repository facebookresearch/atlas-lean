/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Nullstellensatz

/-!
# Zariski closure of the coalescence image

For `n ≥ 2` and `k ≥ 2`, the complex Zariski closure of the embedded real image
`coalSet n k` is `monomialJoinCone n (k−1)`. Each epoch sum rewrites as the base
inverse-pair-count point plus a combination of monomial-curve points, so the embedded
image lies in the spanning set of the cone. Conversely, composing any polynomial that
vanishes on the embedded image with the epoch-sum and spanning parametrizations gives
polynomials that vanish on a real box, hence vanish identically, so both vanishing
ideals agree and the two Zariski closures coincide.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Appendix, Lemma 9.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS

/-- Each epoch-sum term is the scaled difference of consecutive cumulative powers. -/
private theorem term_eq_pow_sub (F : Type*) [Field F] (aN J : ℕ) (x y : ℕ → F) :
    y J / aN * (∏ r ∈ Finset.range J, x r ^ aN) * (1 - x J ^ aN) =
    y J / aN * ((∏ r ∈ Finset.range J, x r) ^ aN -
      (∏ r ∈ Finset.range (J + 1), x r) ^ aN) := by
  have hpow : (∏ r ∈ Finset.range J, x r ^ aN) = (∏ r ∈ Finset.range J, x r) ^ aN :=
    Finset.prod_pow _ _ _
  have hsucc : (∏ r ∈ Finset.range (J + 1), x r) =
      (∏ r ∈ Finset.range J, x r) * x J :=
    Finset.prod_range_succ _ _
  rw [hpow, hsucc, mul_pow]
  ring

/-- The last cumulative product vanishes when the last factor does. -/
private theorem last_partProd_eq_zero (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k)
    (x : ℕ → F) (hlast : x (k - 1) = 0) :
    ∏ r ∈ Finset.range k, x r = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hlast

/-- Telescope the epoch sum into base point plus curve contributions, by summation by parts. -/
private theorem telescope_by_parts (F : Type*) [Field F] (k aN : ℕ) (hk : 2 ≤ k)
    (ha : 1 ≤ aN) (x y : ℕ → F) (hlast : x (k - 1) = 0) :
    ∑ J ∈ Finset.range k, y J / aN * ((∏ r ∈ Finset.range J, x r) ^ aN -
      (∏ r ∈ Finset.range (J + 1), x r) ^ aN) =
    y 0 / aN + ∑ j ∈ Finset.range (k - 1),
      (y (j + 1) - y j) * (∏ r ∈ Finset.range (j + 1), x r) ^ aN / aN := by
  have hP0 : (∏ r ∈ Finset.range 0, x r) ^ aN = 1 := by
    simp
  have hPk : (∏ r ∈ Finset.range k, x r) ^ aN = 0 := by
    rw [last_partProd_eq_zero F k hk x hlast, zero_pow (by omega : aN ≠ 0)]
  have hG : ∀ m, (∑ i ∈ Finset.range m, ((∏ r ∈ Finset.range i, x r) ^ aN -
      (∏ r ∈ Finset.range (i + 1), x r) ^ aN))
      = (∏ r ∈ Finset.range 0, x r) ^ aN - (∏ r ∈ Finset.range m, x r) ^ aN :=
    fun m => Finset.sum_range_sub' (fun J => (∏ r ∈ Finset.range J, x r) ^ aN) m
  have hparts := Finset.sum_range_by_parts (fun J => y J / aN)
    (fun J => (∏ r ∈ Finset.range J, x r) ^ aN - (∏ r ∈ Finset.range (J + 1), x r) ^ aN) k
  simp only [smul_eq_mul] at hparts
  simp only [hG, hP0, hPk] at hparts
  have hftel : (∑ i ∈ Finset.range (k - 1), (y (i + 1) / aN - y i / aN))
      = y (k - 1) / aN - y 0 / aN :=
    Finset.sum_range_sub (fun J => y J / aN) (k - 1)
  have hsplit : (∑ i ∈ Finset.range (k - 1), (y (i + 1) / aN - y i / aN) *
      (1 - (∏ r ∈ Finset.range (i + 1), x r) ^ aN))
      = (∑ i ∈ Finset.range (k - 1), (y (i + 1) / aN - y i / aN)) -
        ∑ i ∈ Finset.range (k - 1), (y (i + 1) / aN - y i / aN) *
          (∏ r ∈ Finset.range (i + 1), x r) ^ aN := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit, hftel] at hparts
  have hmatch : (∑ i ∈ Finset.range (k - 1), (y (i + 1) / aN - y i / aN) *
      (∏ r ∈ Finset.range (i + 1), x r) ^ aN)
      = ∑ j ∈ Finset.range (k - 1),
        (y (j + 1) - y j) * (∏ r ∈ Finset.range (j + 1), x r) ^ aN / aN := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hmatch] at hparts
  linear_combination hparts

/-- The epoch sum by its spanning-set presentation over any field. -/
private theorem epochSum_telescope (F : Type*) [Field F] (k aN : ℕ) (hk : 2 ≤ k)
    (ha : 1 ≤ aN) (x y : ℕ → F) (hlast : x (k - 1) = 0) :
    ∑ J ∈ Finset.range k, y J / aN * (∏ r ∈ Finset.range J, x r ^ aN) * (1 - x J ^ aN) =
    y 0 / aN + ∑ j : Fin (k - 1), ((y (↑j + 1) - y ↑j) *
      (∏ r ∈ Finset.range (↑j + 1), x r)) *
      (∏ r ∈ Finset.range (↑j + 1), x r) ^ (aN - 1) / aN := by
  have h1 : ∀ J ∈ Finset.range k, y J / aN * (∏ r ∈ Finset.range J, x r ^ aN) *
        (1 - x J ^ aN)
      = y J / aN * ((∏ r ∈ Finset.range J, x r) ^ aN -
        (∏ r ∈ Finset.range (J + 1), x r) ^ aN) :=
    fun J _ => term_eq_pow_sub F aN J x y
  rw [Finset.sum_congr rfl h1, telescope_by_parts F k aN hk ha x y hlast]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  show (y (↑j + 1) - y ↑j) * (∏ r ∈ Finset.range (↑j + 1), x r) ^ aN / aN = _
  rw [(mul_pow_sub_one (by omega) _).symm]
  ring

/-- The embedded coalescence image lies in the spanning set of the cone. -/
private theorem embedded_coalSet_subset_span (n k : ℕ) (hk : 2 ≤ k) :
    (fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k ⊆
    {v | ∃ (u₀ : ℂ) (w s t : Fin (k - 1) → ℂ), (∀ j, s j ≠ 0 ∨ t j ≠ 0) ∧
      v = u₀ • monomialLift n 1 1 + ∑ j, w j • monomialLift n (s j) (t j)} := by
  rintro v ⟨c, ⟨h, rfl⟩, rfl⟩
  have hlast : epochFactor h (k - 1) = 0 := by
    simp [epochFactor, show ¬ (k - 1 + 1 < k) by omega]
  refine ⟨(h.size 0 : ℂ), (fun j => (((h.size (↑j + 1) - h.size ↑j) *
      ∏ r ∈ Finset.range (↑j + 1), epochFactor h r : ℝ) : ℂ)),
    (fun _ => 1), (fun j => ((∏ r ∈ Finset.range (↑j + 1), epochFactor h r : ℝ) : ℂ)),
    (fun j => Or.inl one_ne_zero), ?_⟩
  funext i
  have ha0 : 0 < (i.val + 2).choose 2 := Nat.choose_pos (by omega : 2 ≤ i.val + 2)
  have ha1 : 1 ≤ (i.val + 2).choose 2 := ha0
  have hmean : coalVector n h.sizeFn i
      = epochSum k ((i.val + 2).choose 2) (epochFactor h) h.size :=
    firstCoalMean_eq_epochSum h (by omega) (by omega)
  have htel := epochSum_telescope ℝ k ((i.val + 2).choose 2) hk ha1
    (epochFactor h) h.size hlast
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, monomialLift, one_pow, one_mul]
  rw [hmean]
  simp only [epochSum]
  rw [htel, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · push_cast
    ring
  · apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring

/-- Each `a = choose (i+2) 2` is at most `D = choose n 2`. -/
private theorem choose_le_D (n : ℕ) (i : Fin (n - 1)) :
    (i.val + 2).choose 2 ≤ n.choose 2 := by
  apply Nat.choose_le_choose 2
  have hii := i.isLt
  omega

/-- `H` coordinate polynomial in `(y, x)` variables for a fixed pair count `a`.
Tag `0` carries sizes `y`, tag `1` carries factors `x`; the last factor is `0`. -/
private noncomputable def Hcoord (k a : ℕ) : MvPolynomial (Fin 2 × ℕ) ℂ :=
  (∑ J ∈ Finset.range (k - 1), MvPolynomial.X (0, J) *
    (∏ r ∈ Finset.range J, MvPolynomial.X (1, r) ^ a) *
    (1 - MvPolynomial.X (1, J) ^ a) * MvPolynomial.C ((a : ℂ)⁻¹)) +
  MvPolynomial.X (0, k - 1) * (∏ r ∈ Finset.range (k - 1), MvPolynomial.X (1, r) ^ a) *
    MvPolynomial.C ((a : ℂ)⁻¹)

/-- Evaluation of `Hcoord` is the complex epoch-sum form. -/
private theorem eval_Hcoord (k a : ℕ) (θ : Fin 2 × ℕ → ℂ) :
    MvPolynomial.eval θ (Hcoord k a) =
    (∑ J ∈ Finset.range (k - 1), θ (0, J) *
      (∏ r ∈ Finset.range J, θ (1, r) ^ a) *
      (1 - θ (1, J) ^ a) * ((a : ℂ)⁻¹)) +
    θ (0, k - 1) * (∏ r ∈ Finset.range (k - 1), θ (1, r) ^ a) * ((a : ℂ)⁻¹) := by
  simp [Hcoord]

/-- On real parameters, `Hcoord` evaluates to the coerced epoch sum. -/
private theorem eval_Hcoord_real (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a)
    (y x : ℕ → ℝ) (θ : Fin 2 × ℕ → ℂ)
    (hy : ∀ J, θ (0, J) = (y J : ℂ)) (hx : ∀ r, θ (1, r) = (x r : ℂ)) :
    MvPolynomial.eval θ (Hcoord k a) =
    ((epochSum k a (Function.update x (k - 1) 0) y : ℝ) : ℂ) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
  have hane : a ≠ 0 := by omega
  have hupd : ∀ r ∈ Finset.range (k - 1), Function.update x (k - 1) 0 r = x r := by
    intro r hr
    apply Function.update_of_ne
    simp only [Finset.mem_range] at hr
    omega
  have hsplit : epochSum k a (Function.update x (k - 1) 0) y =
      (∑ J ∈ Finset.range (k - 1), y J / a *
        (∏ r ∈ Finset.range J, Function.update x (k - 1) 0 r ^ a) *
        (1 - Function.update x (k - 1) 0 J ^ a)) +
      y (k - 1) / a * (∏ r ∈ Finset.range (k - 1), Function.update x (k - 1) 0 r ^ a) *
        (1 - Function.update x (k - 1) 0 (k - 1) ^ a) := by
    unfold epochSum
    have h := Finset.sum_range_succ (fun J => y J / a *
      (∏ r ∈ Finset.range J, Function.update x (k - 1) 0 r ^ a) *
      (1 - Function.update x (k - 1) 0 J ^ a)) (k - 1)
    rw [hk1] at h
    exact h
  rw [eval_Hcoord]
  simp only [hy, hx]
  rw [hsplit, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro J hJ
    have hJk : J ≠ k - 1 := by
      simp only [Finset.mem_range] at hJ
      omega
    have hprods : (∏ r ∈ Finset.range J, Function.update x (k - 1) 0 r ^ a)
        = ∏ r ∈ Finset.range J, x r ^ a := by
      apply Finset.prod_congr rfl
      intro r hr
      rw [hupd r (Finset.mem_range.mpr (by
        simp only [Finset.mem_range] at hr hJ ⊢
        omega))]
    have hterm : Function.update x (k - 1) 0 J = x J :=
      Function.update_of_ne hJk 0 x
    rw [hprods, hterm]
    push_cast
    ring
  · have hprods : (∏ r ∈ Finset.range (k - 1), Function.update x (k - 1) 0 r ^ a)
        = ∏ r ∈ Finset.range (k - 1), x r ^ a := by
      apply Finset.prod_congr rfl
      intro r hr
      rw [hupd r hr]
    rw [hprods, Function.update_self, zero_pow hane]
    push_cast
    ring

/-- The composed polynomial `H` vanishes on the real parameter box. -/
private theorem Hvanishes_on_box (n k : ℕ) (hk : 2 ≤ k)
    (p : MvPolynomial (Fin (n - 1)) ℂ)
    (hp : p ∈ MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k))
    (θ : Fin 2 × ℕ → ℂ)
    (hθ : ∀ v : Fin 2 × ℕ, θ v ∈ Complex.ofReal '' Set.Ioo (0 : ℝ) 1) :
    MvPolynomial.eval θ (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => Hcoord k ((i.val + 2).choose 2)) p) = 0 := by
  have hmem : ∀ v : Fin 2 × ℕ, ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ θ v = (r : ℂ) := by
    intro v
    have hv := hθ v
    rw [Set.mem_image] at hv
    obtain ⟨r, hr, hreq⟩ := hv
    exact ⟨r, hr, hreq.symm⟩
  choose y hy using fun J => hmem (0, J)
  choose x hx using fun r => hmem (1, r)
  have hx'Ioo : ∀ j, j + 1 < k → Function.update x (k - 1) 0 j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j hj
    have hjk : j ≠ k - 1 := by omega
    rw [Function.update_of_ne hjk]
    exact (hx j).1
  have hlast' : Function.update x (k - 1) 0 (k - 1) = 0 :=
    Function.update_self _ _ _
  have hypos : ∀ j < k, 0 < y j := fun j _ => ((hy j).1).1
  have hc : (fun i => epochSum k ((i.val + 2).choose 2) (Function.update x (k - 1) 0) y)
      ∈ coalSet n k := by
    rw [mem_coalSet_iff_epochSum (by omega : 0 < k)]
    exact ⟨Function.update x (k - 1) 0, y, hx'Ioo, hlast', hypos, fun i => rfl⟩
  have hmemS1 : (fun i => ((epochSum k ((i.val + 2).choose 2)
      (Function.update x (k - 1) 0) y : ℝ) : ℂ))
      ∈ (fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k :=
    ⟨_, hc, rfl⟩
  have hp0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hp) _ hmemS1
  -- Composition via `eval_assoc` (the `Eval` form of `aeval_bind₁`); `eval`/`aeval` agree.
  rw [← MvPolynomial.eval_assoc]
  change MvPolynomial.aeval (fun i : Fin (n - 1) =>
    MvPolynomial.eval θ (Hcoord k ((i.val + 2).choose 2))) p = 0
  have hmatch : (fun i : Fin (n - 1) => MvPolynomial.eval θ (Hcoord k ((i.val + 2).choose 2)))
      = (fun i : Fin (n - 1) => ((epochSum k ((i.val + 2).choose 2)
        (Function.update x (k - 1) 0) y : ℝ) : ℂ)) := by
    funext i
    have ha1 : 1 ≤ (i.val + 2).choose 2 := Nat.choose_pos (by omega : 2 ≤ i.val + 2)
    exact eval_Hcoord_real k _ hk ha1 y x θ (fun J => (hy J).2) (fun r => (hx r).2)
  rw [hmatch]
  exact hp0

/-- The composed polynomial `H` is identically zero. -/
private theorem Heq_zero (n k : ℕ) (_hn : 2 ≤ n) (hk : 2 ≤ k)
    (p : MvPolynomial (Fin (n - 1)) ℂ)
    (hp : p ∈ MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k)) :
    MvPolynomial.eval₂ MvPolynomial.C (fun i => Hcoord k ((i.val + 2).choose 2)) p = 0 := by
  apply MvPolynomial.funext_set (fun _ : Fin 2 × ℕ => Complex.ofReal '' Set.Ioo (0 : ℝ) 1)
  · intro v
    exact Set.Infinite.image (fun a _ b _ h => by exact_mod_cast h)
      (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1))
  · intro θ hθ
    have h0 := Hvanishes_on_box n k hk p hp θ (fun v => hθ v (Set.mem_univ v))
    rw [h0]
    exact (map_zero _).symm

/-- A `G` variable: tag `0,1,2,3` selects `u₀, w, s, t`. -/
private noncomputable def Gvar (t : Fin 4) (m : ℕ) : MvPolynomial (Fin 4 × ℕ) ℂ :=
  MvPolynomial.X (t, m)

/-- `G` coordinate polynomial in `(u₀, w, s, t)` variables. -/
private noncomputable def Gcoord (r D a : ℕ) : MvPolynomial (Fin 4 × ℕ) ℂ :=
  Gvar 0 0 * MvPolynomial.C ((a : ℂ)⁻¹) +
  ∑ j : Fin r, Gvar 1 ↑j * Gvar 2 ↑j ^ (D - a) *
    Gvar 3 ↑j ^ (a - 1) * MvPolynomial.C ((a : ℂ)⁻¹)

/-- Evaluation of `Gcoord` is the complex spanning form. -/
private theorem eval_Gcoord (r D a : ℕ) (θ : Fin 4 × ℕ → ℂ) :
    MvPolynomial.eval θ (Gcoord r D a) =
    θ (0, 0) * ((a : ℂ)⁻¹) +
    ∑ j : Fin r, θ (1, ↑j) * θ (2, ↑j) ^ (D - a) *
      θ (3, ↑j) ^ (a - 1) * ((a : ℂ)⁻¹) := by
  simp [Gcoord, Gvar]

/-- Homogeneity: absorb `s ^ (D-1)` into the coefficient to reach the `s = 1` slice. -/
private theorem homog (D a : ℕ) (ha : 1 ≤ a) (had : a ≤ D) (w s t : ℂ) (hs : s ≠ 0) :
    w * s ^ (D - a) * t ^ (a - 1) * ((a : ℂ)⁻¹)
    = (w * s ^ (D - 1)) * (t / s) ^ (a - 1) * ((a : ℂ)⁻¹) := by
  have hexp : D - a + (a - 1) = D - 1 := by omega
  have hpow : s ^ (D - 1) = s ^ (D - a) * s ^ (a - 1) := by
    conv_lhs => rw [← hexp]
    rw [pow_add]
  have hs' : s ^ (a - 1) ≠ 0 := pow_ne_zero _ hs
  rw [div_pow, hpow]
  field_simp

/-- Points of the real parameter box are nonzero as complex numbers. -/
private theorem box_ne_zero (z : ℂ) (h : z ∈ Complex.ofReal '' Set.Ioo (0 : ℝ) 1) :
    z ≠ 0 := by
  rw [Set.mem_image] at h
  obtain ⟨r, hr, rfl⟩ := h
  intro h0
  have hr0 : r = 0 := by exact_mod_cast h0
  linarith [hr.1]

/-- Cumulative products recover the ratios: `P_J = z_{J-1}`. -/
private theorem partProd_eq (r : ℕ) (z x : ℕ → ℂ)
    (hz : ∀ j < r, z j ≠ 0) (hx0 : 0 < r → x 0 = z 0)
    (hxS : ∀ J, 1 ≤ J → J < r → x J = z J / z (J - 1)) :
    ∀ J, 1 ≤ J → J ≤ r → (∏ r' ∈ Finset.range J, x r') = z (J - 1) := by
  intro J
  induction J with
  | zero => intro h1 _; exact absurd h1 (by omega)
  | succ J ih =>
    intro h1 hle
    by_cases hJ0 : J = 0
    · subst hJ0
      rw [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      exact hx0 (by omega)
    · have h1J : 1 ≤ J := by omega
      have hJr : J ≤ r := by omega
      have hJr' : J < r := by omega
      rw [Finset.prod_range_succ, ih h1J hJr, hxS J h1J hJr']
      have hzne : z (J - 1) ≠ 0 := hz _ (by omega)
      change z (J - 1) * (z J / z (J - 1)) = z J
      field_simp

/-- Split the epoch sum into the head range and the last term. -/
private theorem epochSum_split (F : Type*) [Field F] (k a : ℕ) (hk : 2 ≤ k)
    (x y : ℕ → F) :
    ∑ J ∈ Finset.range k, y J / a * (∏ r ∈ Finset.range J, x r ^ a) * (1 - x J ^ a)
    = (∑ J ∈ Finset.range (k - 1), y J / a * (∏ r ∈ Finset.range J, x r ^ a) *
        (1 - x J ^ a)) +
      y (k - 1) / a * (∏ r ∈ Finset.range (k - 1), x r ^ a) * (1 - x (k - 1) ^ a) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
  have h := Finset.sum_range_succ (fun J => y J / a * (∏ r ∈ Finset.range J, x r ^ a) *
    (1 - x J ^ a)) (k - 1)
  rw [hk1] at h
  exact h

/-- Reconstructed size differences from `(w, s, t)` data. -/
private noncomputable def Gd (θ : Fin 4 × ℕ → ℂ) (r D : ℕ) : ℕ → ℂ :=
  fun l => if l < r then (θ (1, l) * θ (2, l) ^ (D - 1)) / (θ (3, l) / θ (2, l))
    else 0

/-- Reconstructed sizes. -/
private noncomputable def Gy (θ : Fin 4 × ℕ → ℂ) (r D : ℕ) : ℕ → ℂ :=
  fun J => θ (0, 0) + ∑ l ∈ Finset.range J, Gd θ r D l

/-- Reconstructed factors. -/
private noncomputable def Gx (θ : Fin 4 × ℕ → ℂ) (r : ℕ) : ℕ → ℂ :=
  fun j => if j < r then
    (if j = 0 then θ (3, j) / θ (2, j)
      else (θ (3, j) / θ (2, j)) / (θ (3, j - 1) / θ (2, j - 1))) else 0

/-- The `(y, x)` point encoded for `H`. -/
private noncomputable def Gth (θ : Fin 4 × ℕ → ℂ) (r D : ℕ) : Fin 2 × ℕ → ℂ :=
  fun v => if v.1 = 0 then Gy θ r D v.2 else Gx θ r v.2

/-- The composed polynomial `G` vanishes on the real parameter box. -/
private theorem Gvanishes_on_box (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (p : MvPolynomial (Fin (n - 1)) ℂ)
    (hp : p ∈ MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k))
    (θ : Fin 4 × ℕ → ℂ)
    (hθ : ∀ v : Fin 4 × ℕ, θ v ∈ Complex.ofReal '' Set.Ioo (0 : ℝ) 1) :
    MvPolynomial.eval θ (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => Gcoord (k - 1) (n.choose 2) ((i.val + 2).choose 2)) p) = 0 := by
  set D : ℕ := n.choose 2 with hDdef
  have hne : ∀ (t : Fin 4) (m : ℕ), θ (t, m) ≠ 0 :=
    fun t m => box_ne_zero _ (hθ (t, m))
  have hz : ∀ j < k - 1, θ (3, j) / θ (2, j) ≠ 0 :=
    fun j _ => div_ne_zero (hne 3 j) (hne 2 j)
  have hGth0 : ∀ J, Gth θ (k - 1) D (0, J) = Gy θ (k - 1) D J := by
    intro J
    simp [Gth]
  have hGth1 : ∀ r, Gth θ (k - 1) D (1, r) = Gx θ (k - 1) r := by
    intro r
    have h10 : (1, r).1 ≠ (0 : Fin 2) := by
      change (1 : Fin 2) ≠ 0
      decide
    simp [Gth, h10]
  have hydiff : ∀ J, Gy θ (k - 1) D (J + 1) - Gy θ (k - 1) D J
      = Gd θ (k - 1) D J := by
    intro J
    simp only [Gy]
    rw [Finset.sum_range_succ]
    ring
  have hy0 : Gy θ (k - 1) D 0 = θ (0, 0) := by simp [Gy]
  have hd : ∀ l < k - 1, Gd θ (k - 1) D l
      = (θ (1, l) * θ (2, l) ^ (D - 1)) / (θ (3, l) / θ (2, l)) := by
    intro l hl
    simp [Gd, hl]
  have hx0 : Gx θ (k - 1) 0 = θ (3, 0) / θ (2, 0) := by
    simp [Gx, show (0 : ℕ) < k - 1 from by omega]
  have hxS : ∀ J, 1 ≤ J → J < k - 1 → Gx θ (k - 1) J
      = (θ (3, J) / θ (2, J)) / (θ (3, J - 1) / θ (2, J - 1)) := by
    intro J h1 hJr
    simp [Gx, hJr, show ¬ J = 0 from by omega]
  have hxlast : Gx θ (k - 1) (k - 1) = 0 := by
    simp [Gx]
  have hP : ∀ m < k - 1, (∏ r' ∈ Finset.range (m + 1), Gx θ (k - 1) r')
      = θ (3, m) / θ (2, m) := by
    intro m hm
    exact partProd_eq (k - 1) (fun j => θ (3, j) / θ (2, j)) (Gx θ (k - 1))
      hz (fun _ => hx0) (fun J h1 hJr => hxS J h1 hJr) (m + 1) (by omega) (by omega)
  have hH0 := Heq_zero n k hn hk p hp
  have hHeval : MvPolynomial.eval (Gth θ (k - 1) D)
      (MvPolynomial.eval₂ MvPolynomial.C (fun i => Hcoord k ((i.val + 2).choose 2)) p)
      = 0 := by
    rw [hH0]
    exact map_zero _
  rw [← MvPolynomial.eval_assoc] at hHeval
  rw [← MvPolynomial.eval_assoc]
  change MvPolynomial.aeval (fun i : Fin (n - 1) =>
    MvPolynomial.eval θ (Gcoord (k - 1) D ((i.val + 2).choose 2))) p = 0
  have hmatch : (fun i : Fin (n - 1) =>
        MvPolynomial.eval θ (Gcoord (k - 1) D ((i.val + 2).choose 2)))
      = (fun i : Fin (n - 1) => MvPolynomial.eval (Gth θ (k - 1) D)
        (Hcoord k ((i.val + 2).choose 2))) := by
    funext i
    set a : ℕ := (i.val + 2).choose 2 with hadef
    have ha1 : 1 ≤ a := by rw [hadef]; exact Nat.choose_pos (by omega : 2 ≤ i.val + 2)
    have had : a ≤ D := by rw [hadef, hDdef]; exact choose_le_D n i
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : a ≠ 0)
    rw [eval_Gcoord, eval_Hcoord]
    simp only [hGth0, hGth1]
    have hlastmatch : Gy θ (k - 1) D (k - 1) *
          (∏ r ∈ Finset.range (k - 1), Gx θ (k - 1) r ^ a) * ((a : ℂ)⁻¹)
        = Gy θ (k - 1) D (k - 1) / a *
          (∏ r ∈ Finset.range (k - 1), Gx θ (k - 1) r ^ a) *
          (1 - Gx θ (k - 1) (k - 1) ^ a) := by
      rw [hxlast, zero_pow (by omega : a ≠ 0), sub_zero, mul_one]
      ring
    have hHsplit : (∑ J ∈ Finset.range (k - 1), Gy θ (k - 1) D J *
          (∏ r ∈ Finset.range J, Gx θ (k - 1) r ^ a) *
          (1 - Gx θ (k - 1) J ^ a) * ((a : ℂ)⁻¹)) +
          Gy θ (k - 1) D (k - 1) * (∏ r ∈ Finset.range (k - 1), Gx θ (k - 1) r ^ a) *
          ((a : ℂ)⁻¹)
        = ∑ J ∈ Finset.range k, Gy θ (k - 1) D J / a *
          (∏ r ∈ Finset.range J, Gx θ (k - 1) r ^ a) * (1 - Gx θ (k - 1) J ^ a) := by
      have hper : ∀ J ∈ Finset.range (k - 1), Gy θ (k - 1) D J *
            (∏ r ∈ Finset.range J, Gx θ (k - 1) r ^ a) *
            (1 - Gx θ (k - 1) J ^ a) * ((a : ℂ)⁻¹)
          = Gy θ (k - 1) D J / a * (∏ r ∈ Finset.range J, Gx θ (k - 1) r ^ a) *
            (1 - Gx θ (k - 1) J ^ a) := by
        intro J _
        ring
      rw [Finset.sum_congr rfl hper, hlastmatch, ← epochSum_split _ _ _ hk]
    rw [hHsplit, epochSum_telescope ℂ k a hk ha1 (Gx θ (k - 1)) (Gy θ (k - 1) D) hxlast]
    rw [hy0]
    have hbase : θ (0, 0) * ((a : ℂ)⁻¹) = θ (0, 0) / a := by ring
    have hsum : (∑ j : Fin (k - 1), θ (1, ↑j) * θ (2, ↑j) ^ (D - a) *
          θ (3, ↑j) ^ (a - 1) * ((a : ℂ)⁻¹))
        = ∑ j : Fin (k - 1), ((Gy θ (k - 1) D (↑j + 1) - Gy θ (k - 1) D ↑j) *
          (∏ r ∈ Finset.range (↑j + 1), Gx θ (k - 1) r)) *
          (∏ r ∈ Finset.range (↑j + 1), Gx θ (k - 1) r) ^ (a - 1) / a := by
      apply Finset.sum_congr rfl
      intro j _
      have hm : (↑j : ℕ) < k - 1 := j.isLt
      rw [homog _ _ ha1 had _ _ _ (hne 2 ↑j)]
      rw [hydiff, hd _ hm, hP _ hm]
      have hzne : θ (3, (↑j : ℕ)) / θ (2, (↑j : ℕ)) ≠ 0 := hz _ hm
      have hsne : θ (2, (↑j : ℕ)) ≠ 0 := hne 2 _
      have htne : θ (3, (↑j : ℕ)) ≠ 0 := hne 3 _
      field_simp
    rw [hbase, hsum]
  rw [hmatch]
  exact hHeval

/-- The composed polynomial `G` is identically zero. -/
private theorem Geq_zero (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (p : MvPolynomial (Fin (n - 1)) ℂ)
    (hp : p ∈ MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k)) :
    MvPolynomial.eval₂ MvPolynomial.C
      (fun i => Gcoord (k - 1) (n.choose 2) ((i.val + 2).choose 2)) p = 0 := by
  apply MvPolynomial.funext_set (fun _ : Fin 4 × ℕ => Complex.ofReal '' Set.Ioo (0 : ℝ) 1)
  · intro v
    exact Set.Infinite.image (fun a _ b _ h => by exact_mod_cast h)
      (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1))
  · intro θ hθ
    have h0 := Gvanishes_on_box n k hn hk p hp θ (fun v => hθ v (Set.mem_univ v))
    rw [h0]
    exact (map_zero _).symm

/-- **Zariski closure of the coalescence image of piecewise-constant histories.** For `n ≥ 2`,
`k ≥ 2`, the complex Zariski closure of the real image `coalSet n k` embedded coordinatewise in
complex space is `monomialJoinCone n (k−1)`: the cone over the join of the inverse-pair-count point
with the `(k−2)`-nd secant of the monomial curve (Rosen, Bhaskar, Roch and Song 2018, Appendix,
Lemma 9). The secant uses `k−1` points. -/
public theorem coal_zariski_closure {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k)) =
        monomialJoinCone n (k - 1)
    := by
  apply le_antisymm
  · apply MvPolynomial.zeroLocus_anti_mono
    apply MvPolynomial.vanishingIdeal_anti_mono
    exact embedded_coalSet_subset_span n k hk
  · apply MvPolynomial.zeroLocus_anti_mono
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro v hv
    obtain ⟨u₀, w, s, t, _hst, rfl⟩ := hv
    set θ : Fin 4 × ℕ → ℂ := fun v =>
      if v.1 = 0 then (if v.2 = 0 then u₀ else 0)
      else if v.1 = 1 then (if h : v.2 < k - 1 then w ⟨v.2, h⟩ else 0)
      else if v.1 = 2 then (if h : v.2 < k - 1 then s ⟨v.2, h⟩ else 0)
      else (if h : v.2 < k - 1 then t ⟨v.2, h⟩ else 0) with hθdef
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    have hθ00 : θ (0, 0) = u₀ := by simp [hθdef]
    have hθ1 : ∀ j : Fin (k - 1), θ (1, ↑j) = w j := by
      intro j
      have e1 : (1, (↑j : ℕ)).1 ≠ (0 : Fin 4) := h10
      simp [hθdef, e1, j.isLt]
    have hθ2 : ∀ j : Fin (k - 1), θ (2, ↑j) = s j := by
      intro j
      have e1 : (2, (↑j : ℕ)).1 ≠ (0 : Fin 4) := h20
      have e2 : (2, (↑j : ℕ)).1 ≠ (1 : Fin 4) := h21
      simp [hθdef, e1, e2, j.isLt]
    have hθ3 : ∀ j : Fin (k - 1), θ (3, ↑j) = t j := by
      intro j
      have e1 : (3, (↑j : ℕ)).1 ≠ (0 : Fin 4) := by
        change (3 : Fin 4) ≠ 0
        decide
      have e2 : (3, (↑j : ℕ)).1 ≠ (1 : Fin 4) := h31
      have e3 : (3, (↑j : ℕ)).1 ≠ (2 : Fin 4) := h32
      simp [hθdef, e1, e2, e3, j.isLt]
    have hG0 := Geq_zero n k hn hk p hp
    have heval0 : MvPolynomial.eval θ (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => Gcoord (k - 1) (n.choose 2) ((i.val + 2).choose 2)) p) = 0 := by
      rw [hG0]
      exact map_zero _
    rw [← MvPolynomial.eval_assoc] at heval0
    have heval0' : MvPolynomial.aeval (fun i : Fin (n - 1) =>
        MvPolynomial.eval θ (Gcoord (k - 1) (n.choose 2) ((i.val + 2).choose 2))) p = 0 :=
      heval0
    have hmatchV : (fun i : Fin (n - 1) => MvPolynomial.eval θ
          (Gcoord (k - 1) (n.choose 2) ((i.val + 2).choose 2)))
        = u₀ • monomialLift n 1 1 + ∑ j, w j • monomialLift n (s j) (t j) := by
      funext i
      rw [eval_Gcoord]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, monomialLift, one_pow, one_mul,
        smul_eq_mul]
      have hbaseV : θ (0, 0) * (((i.val + 2).choose 2 : ℂ)⁻¹)
          = u₀ * (1 / (((i.val + 2).choose 2 : ℕ) : ℂ)) := by
        rw [hθ00]
        ring
      have hsumV : (∑ j : Fin (k - 1), θ (1, ↑j) * θ (2, ↑j) ^ (n.choose 2 - (i.val + 2).choose 2) *
            θ (3, ↑j) ^ ((i.val + 2).choose 2 - 1) * (((i.val + 2).choose 2 : ℂ)⁻¹))
          = ∑ j : Fin (k - 1), w j * (s j ^ (n.choose 2 - (i.val + 2).choose 2) *
            t j ^ ((i.val + 2).choose 2 - 1) / (((i.val + 2).choose 2 : ℕ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hθ1 j, hθ2 j, hθ3 j]
        ring
      rw [hbaseV, hsumV]
    rw [hmatchV] at heval0'
    exact heval0'

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
