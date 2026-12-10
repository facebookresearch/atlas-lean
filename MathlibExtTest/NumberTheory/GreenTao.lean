/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.Varnavides
import MathlibExt.Combinatorics.Additive.DenseModel
import MathlibExt.Combinatorics.Additive.RelativeSimplexCounting
import MathlibExt.Combinatorics.Additive.RelativeSzemeredi
import MathlibExt.NumberTheory.GreenTao
import MathlibExt.NumberTheory.GreenTao.SmoothCutoffFourier
import MathlibExt.NumberTheory.GreenTao.EulerProductEstimate
import MathlibExt.NumberTheory.GreenTao.LinearFormsEstimate
import MathlibExt.NumberTheory.GreenTao.PrimeMajorant
import Mathlib.Tactic

/-!
# Tests for the Green–Tao theorem

Tests for `MathlibExt.NumberTheory.GreenTao` and the public API of the supporting modules:
the pinned statements (existence forms and the infinitely-many forms), boundary lengths
`k = 0, 1, 2`, small progressions of primes, the colouring form, the constants of the prime
majorant, edge cases of the cut norms, the linear forms condition and the local density, and
application smoke tests for the intermediate theorems.
-/

open MathlibExt.NumberTheory.GreenTao
open MathlibExt.Combinatorics.Additive
open scoped BigOperators

/-! ### The pinned statements -/

example (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) (α : ℝ) (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ))
    (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A :=
  green_tao_relative_density A hA α hα hdens k

example (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (hdens : 0 < Filter.limsup (fun N : ℕ =>
      ((A ∩ Set.Icc 1 N).ncard : ℝ) / (Nat.primeCounting N : ℝ)) Filter.atTop)
    (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A :=
  green_tao_limsup A hA hdens k

example (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) (α : ℝ) (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ))
    (k B : ℕ) :
    ∃ a ≥ B, ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A :=
  green_tao_relative_density_frequently A hA α hα hdens k B

example (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) (α : ℝ) (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ))
    (k : ℕ) :
    Set.Infinite {p : ℕ × ℕ | 0 < p.2 ∧ ∀ i : ℕ, i < k → p.1 + i * p.2 ∈ A} :=
  green_tao_relative_density_infinite A hA α hα hdens k

example (k : ℕ) : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → (a + i * d).Prime := green_tao k

example (k B : ℕ) : ∃ a ≥ B, ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → (a + i * d).Prime :=
  green_tao_frequently k B

example (k : ℕ) :
    Set.Infinite {p : ℕ × ℕ | 0 < p.2 ∧ ∀ i : ℕ, i < k → (p.1 + i * p.2).Prime} :=
  green_tao_infinite k

example (k : ℕ) : ∃ S : Set ℕ, S.IsAPOfLength k ∧ ∀ p ∈ S, p.Prime := green_tao_set k

example (k : ℕ) {r : ℕ} (hr : 0 < r) (c : ℕ → Fin r) :
    ∃ a d : ℕ, 0 < d ∧ ∃ γ : Fin r, ∀ i : ℕ, i < k → (a + i * d).Prime ∧ c (a + i * d) = γ :=
  green_tao_monochromatic k hr c

/-! ### Small progressions of primes: the statement is not vacuous -/

/-- `3, 5, 7` is a progression of three primes. -/
example : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 3 → (a + i * d).Prime :=
  ⟨3, 2, by norm_num, fun i hi => by interval_cases i <;> norm_num⟩

/-- `5, 11, 17, 23, 29` is a progression of five primes. -/
example : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 5 → (a + i * d).Prime :=
  ⟨5, 6, by norm_num, fun i hi => by interval_cases i <;> norm_num⟩

/-- `7, 37, 67, 97, 127, 157` is a progression of six primes. -/
example : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 6 → (a + i * d).Prime :=
  ⟨7, 30, by norm_num, fun i hi => by interval_cases i <;> norm_num⟩

/-- `3, 4, 5` is not a progression of primes: its term `4` is not prime. -/
example : ¬ ∀ i : ℕ, i < 3 → (3 + i * 1).Prime := fun h => by
  have := h 1 (by norm_num)
  norm_num at this

/-! ### Boundary lengths -/

/-- Length `0`: the set form returns the empty progression. -/
example : ∃ S : Set ℕ, S = ∅ ∧ ∀ p ∈ S, p.Prime := by
  obtain ⟨S, hS, hp⟩ := green_tao_set 0
  exact ⟨S, Set.IsAPOfLength.zero.mp hS, hp⟩

/-- Length `1`: there is a prime. -/
example : ∃ p : ℕ, p.Prime := by
  obtain ⟨a, d, -, h⟩ := green_tao 1
  exact ⟨a, by simpa using h 0 one_pos⟩

/-- Length `1` in the set form: a singleton prime. -/
example : ∃ p : ℕ, p.Prime := by
  obtain ⟨S, hS, hp⟩ := green_tao_set 1
  obtain ⟨p, rfl⟩ := Set.IsAPOfLength.one.mp hS
  exact ⟨p, hp p rfl⟩

/-- Length `2`: two distinct primes. -/
example : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q := by
  obtain ⟨a, d, hd, h⟩ := green_tao 2
  exact ⟨a, a + d, by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num),
    by omega⟩

/-- Longer progressions give shorter ones: a progression of length `10` contains one of length
`3` with the same first term and common difference. -/
example : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 3 → (a + i * d).Prime := by
  obtain ⟨a, d, hd, h⟩ := green_tao 10
  exact ⟨a, d, hd, fun i hi => h i (by omega)⟩

/-! ### Unbounded starting points and infinitely many progressions -/

/-- A progression of three primes starting at `100` or later. -/
example : ∃ a ≥ 100, ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 3 → (a + i * d).Prime :=
  green_tao_frequently 3 100

/-- There are two distinct progressions of four primes. -/
example : ∃ p q : ℕ × ℕ, p ≠ q ∧ 0 < p.2 ∧ 0 < q.2 ∧
    (∀ i : ℕ, i < 4 → (p.1 + i * p.2).Prime) ∧ ∀ i : ℕ, i < 4 → (q.1 + i * q.2).Prime := by
  obtain ⟨p, hp, q, hq, hpq⟩ := (green_tao_infinite 4).nontrivial
  exact ⟨p, q, hpq, hp.1, hq.1, hp.2, hq.2⟩

/-! ### The relative density form for the full set of primes -/

example (k : ℕ) : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ {p : ℕ | p.Prime} := by
  refine green_tao_relative_density {p : ℕ | p.Prime} (fun _ h => h) (1 / 2) (by norm_num)
    (fun N₀ => ⟨N₀, le_rfl, ?_⟩) k
  have hcount : ({p : ℕ | p.Prime} ∩ Set.Icc 1 N₀).ncard = Nat.primeCounting N₀ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe,
      Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, h.2.one_le, h.1⟩⟩
  rw [hcount]
  have : (0 : ℝ) ≤ Nat.primeCounting N₀ := Nat.cast_nonneg _
  linarith

/-! ### The colouring form -/

/-- Colouring by parity: some parity class contains `4` primes in progression. Since `2` is
the only even prime, the class is odd. -/
example : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 4 → (a + i * d).Prime ∧ (a + i * d) % 2 = 1 := by
  obtain ⟨a, d, hd, γ, h⟩ := green_tao_monochromatic 4 (r := 2) (by norm_num)
    (fun n => ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩)
  have hval : ∀ i, i < 4 → (a + i * d) % 2 = γ.val := fun i hi =>
    congrArg Fin.val (h i hi).2
  have h0 := hval 0 (by norm_num)
  have h1 := hval 1 (by norm_num)
  have p0 := (h 0 (by norm_num)).1
  have p1 := (h 1 (by norm_num)).1
  simp only [zero_mul, add_zero, one_mul] at h0 h1 p0 p1
  have hγ : γ.val = 1 := by
    rcases p0.eq_two_or_odd with h2 | h2
    · rcases p1.eq_two_or_odd with h3 | h3 <;> omega
    · omega
  exact ⟨a, d, hd, fun i hi => ⟨(h i hi).1, by rw [hval i hi, hγ]⟩⟩

/-- A single colour: the colouring form specializes to `green_tao`. -/
example (k : ℕ) : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → (a + i * d).Prime := by
  obtain ⟨a, d, hd, _γ, h⟩ := green_tao_monochromatic k (r := 1) one_pos (fun _ => 0)
  exact ⟨a, d, hd, fun i hi => (h i hi).1⟩

/-! ### The constants of the majorant and the smooth cutoff -/

example (m : ℕ) : 0 < majorantExponent m := majorantExponent_pos m

example (m : ℕ) : 0 < majorantScale m := majorantScale_pos m

example : majorantExponent 0 = 1 / 82 := by
  norm_num [majorantExponent]

example : chi 0 = 1 := chi_zero

example (x : ℝ) : 0 ≤ chi x ∧ chi x ≤ 1 := ⟨chi_nonneg x, chi_le_one x⟩

example : chi 1 = 0 := chi_eq_zero_of_one_le_abs (by norm_num)

example : 0 < cChi := cChi_pos

example (W b : ℕ) {R : ℝ} (hR : 1 < R) {N : ℕ} [NeZero N] (n : ZMod N) :
    0 ≤ primeMajorant W b R n := primeMajorant_nonneg W b hR n

/-- The majorant is `1` at the even midpoint `N / 2`: the upper half is strict. -/
example (W b : ℕ) (R : ℝ) : primeMajorant (N := 4) W b R 2 = 1 := by
  simp only [primeMajorant]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- The majorant is `1` on the lower half of `ZMod N`. -/
example (W b : ℕ) (R : ℝ) : primeMajorant (N := 10) W b R 3 = 1 := by
  simp only [primeMajorant]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- The smoothed divisor sum at a prime above the truncation level is `log R`. -/
example : smoothDivisorSum 2 (5 : ℕ) = Real.log 2 :=
  smoothDivisorSum_of_prime (by norm_num) Nat.prime_five (by norm_num)

/-! ### The arithmetic cut norm -/

example (m : ℕ) (f : ZMod 5 → ℝ) : 0 ≤ DenseModel.arithCutNorm m f :=
  DenseModel.arithCutNorm_nonneg m f

example (m : ℕ) (f : ZMod 5 → ℝ) : |𝔼 x, f x| ≤ DenseModel.arithCutNorm m f :=
  DenseModel.abs_expect_le_arithCutNorm m f

/-- The cut norm of the zero function vanishes. -/
example (m : ℕ) : DenseModel.arithCutNorm m (0 : ZMod 7 → ℝ) = 0 := by
  refine le_antisymm ?_ (DenseModel.arithCutNorm_nonneg m _)
  exact (DenseModel.arithCutNorm_le_expect_abs m _).trans (by simp)

/-- At cut arity `m = 0` the cut norm is `|𝔼 f|`, so it is a seminorm: the nonzero function
`±1` on `ZMod 2` with mean zero has cut norm `0`. -/
example : DenseModel.arithCutNorm 0 (fun x : ZMod 2 => if x = 0 then (1 : ℝ) else -1) = 0 := by
  refine le_antisymm ((DenseModel.arithCutNorm_le_iff 0 _).mpr fun A => ?_)
    (DenseModel.arithCutNorm_nonneg 0 _)
  have hsub : ∀ (x : Fin 1 → ZMod 2) (i : Fin 1), x ∘ i.succAbove = fun p => p.elim0 :=
    fun x i => funext fun p => p.elim0
  have hmean : (𝔼 x : Fin 1 → ZMod 2, if ∑ j, x j = 0 then (1 : ℝ) else -1) = 0 := by
    rw [Fintype.expect_equiv (Equiv.funUnique (Fin 1) (ZMod 2))
      (fun x : Fin 1 → ZMod 2 => if ∑ j, x j = 0 then (1 : ℝ) else -1)
      (fun y : ZMod 2 => if y = 0 then (1 : ℝ) else -1) (fun x => by simp),
      Fintype.expect_eq_sum_div_card, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide), ite_eq_left rfl, ite_eq_right (by decide)]
    norm_num
  have hmean' : (𝔼 x : Fin (0 + 1) → ZMod 2, if ∑ j, x j = 0 then (1 : ℝ) else -1) = 0 :=
    hmean
  simp only [hsub]
  rw [← Finset.expect_mul, hmean', zero_mul, abs_zero]

/-! ### The linear forms condition -/

/-- The constant majorant `1` satisfies the linear forms condition with error `0`. -/
example {m : ℕ} {X : Fin (m + 2) → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] :
    RelativeSimplexCounting.IsLinearFormsPseudorandom (X := X) (fun _ _ => (1 : ℝ)) 0 := by
  refine ⟨fun _ _ => zero_le_one, fun e => ?_⟩
  simp

/-- The constant majorant `2` fails the linear forms condition with error `1 / 2`: keeping every
factor gives the average `2 ^ 4 = 16`. -/
example : ¬ RelativeSimplexCounting.IsLinearFormsPseudorandom (m := 0) (X := fun _ => Unit)
    (fun _ _ => (2 : ℝ)) (1 / 2) := by
  rintro ⟨-, h⟩
  have h' := h fun _ _ => true
  norm_num [Finset.prod_const, Fintype.card_bool] at h'

/-! ### The local density -/

/-- A nontrivial value: for the form `x` with shift `0`, the condition `2 ∣ x` holds at one of
the two residues modulo `2`. -/
example : localDensity (m := 1) (t := 1) 1 (fun _ _ => 1) (fun _ => 0) (fun _ => 2) = 1 / 2 := by
  unfold localDensity
  generalize hD : (Finset.univ : Finset (Fin 1 × Bool)).lcm (fun _ => 2) = D
  have hD2 : D = 2 := hD ▸ by decide
  subst hD2
  have hcard : ((Finset.univ : Finset (Fin 1 → Fin 2)).filter fun x =>
      ∀ k : Fin 1 × Bool, ((2 : ℕ) : ℤ) ∣ thetaForm 1 (fun _ _ => 1) (fun _ => 0) k.1
        (fun r => ((x r : ℕ) : ℤ))).card = 1 := by decide
  simp only [hcard]
  norm_num

/-- The zero-divisor convention: `localDensity` is `0` when some divisor `d k` is `0`. -/
example {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (d : Fin m × Bool → ℕ)
    (k : Fin m × Bool) (hk : d k = 0) : localDensity W L b d = 0 := by
  have hD : Finset.univ.lcm d = 0 := Finset.lcm_eq_zero_iff.mpr ⟨k, Finset.mem_univ _, hk⟩
  simp [localDensity, hD]

/-! ### Application smoke tests for the intermediate theorems -/

example : ∃ c > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (1 / 2 : ℝ) * (N : ℝ) ≤ (A.card : ℝ) →
    c * (N : ℝ) ^ 2 ≤ ((((Finset.range N) ×ˢ (Finset.Ico 1 N)).filter
      fun p => ∀ i < 3, p.1 + i * p.2 ∈ A).card : ℝ) :=
  Varnavides.varnavides_nat 3 (by norm_num) (1 / 2) (by norm_num)

example : ∃ c > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ f : ZMod N → ℝ,
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (1 / 2 : ℝ) ≤ 𝔼 x, f x →
    c ≤ 𝔼 x : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin 3, f (x + (j : ℕ) • d) :=
  Varnavides.weighted_szemeredi 3 (by norm_num) (1 / 2) (by norm_num)

example : ∃ ε' > 0, ∀ {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G] [DecidableEq G]
    (m : ℕ) (ν f : G → ℝ), (∀ x, 0 ≤ ν x) → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ ν x) →
    DenseModel.arithCutNorm m (ν - 1) ≤ ε' →
    ∃ g : G → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ DenseModel.arithCutNorm m (f - g) ≤ 1 / 10 :=
  DenseModel.dense_model_theorem (1 / 10) (by norm_num)

example {m : ℕ} {X : Fin (m + 2) → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, DecidableEq (X i)] {ν : ∀ j : Fin (m + 2), RelativeSimplexCounting.Face X j → ℝ}
    {η : ℝ} (hν : RelativeSimplexCounting.IsLinearFormsPseudorandom ν η) (hη : 0 ≤ η)
    (j : Fin (m + 2)) :
    RelativeSimplexCounting.faceCutNorm (fun y => ν j y - 1) ^ (2 ^ (m + 1)) ≤
      (2 ^ (2 ^ (m + 1)) : ℝ) * η :=
  RelativeSimplexCounting.faceCutNorm_sub_one_pow_le hν hη j

example (m : ℕ) : ∃ η > 0, ∃ δ > 0, ∀ {X : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (ν g g' : ∀ j : Fin (m + 2), RelativeSimplexCounting.Face X j → ℝ),
    RelativeSimplexCounting.IsLinearFormsPseudorandom ν η →
    (∀ j y, 0 ≤ g j y ∧ g j y ≤ ν j y) → (∀ j y, 0 ≤ g' j y ∧ g' j y ≤ 1) →
    (∀ j, RelativeSimplexCounting.faceCutNorm (fun y => g j y - g' j y) ≤ δ) →
    |(𝔼 x : ∀ i, X i, ∏ j, g j (Fin.removeNth j x)) -
      (𝔼 x : ∀ i, X i, ∏ j, g' j (Fin.removeNth j x))| ≤ 1 / 10 :=
  RelativeSimplexCounting.relative_simplex_counting m (1 / 10) (by norm_num)

example (m : ℕ) : ∃ c > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    Nat.Coprime N (m + 1).factorial → ∀ ν f : ZMod N → ℝ,
    RelativeSzemeredi.IsArithLinearFormsPseudorandom (m := m) ν η →
    (∀ x, 0 ≤ f x ∧ f x ≤ ν x) → (1 / 2 : ℝ) ≤ 𝔼 x, f x →
    c ≤ 𝔼 a : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin (m + 2), f (a + (j : ℕ) • d) :=
  RelativeSzemeredi.relative_szemeredi m (1 / 2) (by norm_num)

example : (chi (Real.log ((3 : ℕ) : ℝ) / Real.log 2) : ℂ) =
    ∫ ξ : ℝ, (((3 : ℕ) : ℂ) ^ (-(((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) /
      (Real.log 2 : ℂ)))) * chiFourier ξ :=
  chi_eq_fourier_integral (by norm_num) (by norm_num)

example : ∫ ξ : ℝ, ∫ ξ' : ℝ, (((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) *
    ((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ' : ℂ)) /
    ((2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ)))) *
    chiFourier ξ * chiFourier ξ' = (cChi : ℂ) :=
  double_integral_chiFourier_eq_cChi

example {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (a : Fin t → ℤ)
    (S : Fin t → ℕ) (hS : ∀ r, 1 ≤ S r) (d : Fin m × Bool → ℕ) (hd : ∀ k, 1 ≤ d k) :
    |(((Fintype.piFinset (fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ)))).filter
        fun x => ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x).card : ℝ) /
        (∏ r : Fin t, (S r : ℝ))
      - localDensity W L b d|
      ≤ ∑ r : Fin t, (((Finset.univ.lcm d : ℕ) : ℝ) / (S r : ℝ)) :=
  abs_box_divisibility_sub_localDensity_le W L b a S hS d hd

example {m t : ℕ} (L : Fin m → Fin t → ℤ) (hL : NoProportionalForms L) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ (R : ℝ), R₀ ≤ R →
      ∀ (b : Fin m → ℤ), (∀ j, Nat.Coprime (b j).natAbs (primorial w)) →
      ∀ (ξ : Fin m × Bool → ℝ), (∀ k, |ξ k| ≤ Real.sqrt (Real.log R)) →
        let W := primorial w
        (Summable fun d : Fin m × Bool → ℕ =>
          if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
            (localDensity W L b d : ℂ) *
              ∏ k : Fin m × Bool, ((ArithmeticFunction.moebius (d k) : ℂ) *
                ((d k : ℂ) ^ (-(zParam R (ξ k)))))
          else 0) ∧
        ‖(∑' d : Fin m × Bool → ℕ,
            if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
              (localDensity W L b d : ℂ) *
                ∏ k : Fin m × Bool, ((ArithmeticFunction.moebius (d k) : ℂ) *
                  ((d k : ℂ) ^ (-(zParam R (ξ k)))))
            else 0)
          - (((W : ℂ) / (Nat.totient W : ℂ)) ^ m *
             ∏ j : Fin m,
               (zParam R (ξ (j, false)) * zParam R (ξ (j, true)) /
                 (zParam R (ξ (j, false)) + zParam R (ξ (j, true)))))‖
          ≤ ε * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m *
             ∏ j : Fin m,
               (‖zParam R (ξ (j, false))‖ * ‖zParam R (ξ (j, true))‖ /
                 ‖zParam R (ξ (j, false)) + zParam R (ξ (j, true))‖)) :=
  euler_product_dirichlet_asymptotic L hL ε hε

example {m t : ℕ} (L : Fin m → Fin t → ℤ) (hL : NoProportionalForms L) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ (R : ℝ), R₀ ≤ R →
      ∀ (b : Fin m → ℤ), (∀ j, Nat.Coprime (b j).natAbs (primorial w)) →
      ∀ (a : Fin t → ℤ) (S : Fin t → ℕ), (∀ r, R ^ (10 * m + 1) ≤ (S r : ℝ)) →
        let W := primorial w
        let B := Fintype.piFinset (fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ)))
        |(∑ x ∈ B, ∏ j : Fin m,
            ((Nat.totient W : ℝ) / ((W : ℝ) * cChi * Real.log R) *
              (smoothDivisorSum R (thetaForm W L b j x)) ^ 2)) / (B.card : ℝ)
          - 1| ≤ ε :=
  linear_forms_estimate L hL ε hε

example (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ b : ℕ, Nat.Coprime b (primorial w) →
        RelativeSzemeredi.IsArithLinearFormsPseudorandom (m := m) (N := N)
          (primeMajorant (primorial w) b ((N : ℝ) ^ majorantExponent m)) η :=
  primeMajorant_linear_forms m η hη

example (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ b : ℕ, b ≤ primorial w → Nat.Coprime b (primorial w) →
        let W := primorial w
        let R := (N : ℝ) ^ majorantExponent m
        RelativeSzemeredi.IsArithLinearFormsPseudorandom (m := m) (N := N)
          (primeMajorant W b R) η ∧
        ∀ n : ZMod N, N / 2 < n.val → (W * n.val + b).Prime →
          majorantScale m * ((Nat.totient W : ℝ) / (W : ℝ)) *
              Real.log ((W * n.val + b : ℕ) : ℝ) ≤
            primeMajorant W b R n :=
  exists_prime_majorant m η hη
