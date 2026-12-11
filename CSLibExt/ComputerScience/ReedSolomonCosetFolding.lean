/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Reed–Solomon folding over multiplicative cosets

Over a field, let `a` and `N` be positive, `g` nonzero and `ω` a primitive
`(a * N)`-th root of unity. The points `cosetPoints a N g ω` enumerate the
multiplicative coset `D = g⟨ω⟩` of size `a * N`, and `poweredCosetPoints a N g ω`
enumerate the powered coset `Dᵃ` of size `N`. Each word on `D` splits into `a`
residue component polynomials (`cosetComponents`) of degree less than `N` which
recover the word, with values given by the inverse DFT on each fiber; `cosetFold`
combines the components with a challenge. The main theorem `coset_folding` proves
the coset counts, the fiber description, the dimensions `a * k` and `k` of the
Reed–Solomon codes on `D` and `Dᵃ` for `k ≤ N`, the component degree bounds with
reconstruction and uniqueness, the inverse-DFT formula, and that for `k ≤ N`
folding sends codewords of the code of dimension `a * k` to codewords of the code
of dimension `k`.

Source: Eli Ben-Sasson, Iddo Bentov, Yinon Horesh and Michael Riabzev,
"Fast Reed–Solomon Interactive Oracle Proofs of Proximity", 45th International
Colloquium on Automata, Languages, and Programming (ICALP 2018), 2018.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon

/-- The points `g * ω ^ i` for `i < a * N`. When `g ≠ 0` and `ω` is a primitive `(a * N)`-th
root of unity, they enumerate the multiplicative coset `g⟨ω⟩` of size `a * N`. -/
def cosetPoints {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin (a * N)) : F :=
  g * ω ^ i.val

/-- The points `(g * ω ^ i) ^ a` for `i < N`. When `g ≠ 0` and `ω` is a primitive `(a * N)`-th
root of unity, they enumerate the powered coset `(g⟨ω⟩)ᵃ`, with one point for each fiber. -/
def poweredCosetPoints {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin N) : F :=
  (g * ω ^ i.val) ^ a

/-- The residue components of the interpolating polynomial: component `r` has coefficient
`m` equal to the original coefficient at `a * m + r`. -/
noncomputable def cosetComponents {F : Type*} [Field F] (a N : ℕ) (g ω : F)
    (f : Fin (a * N) → F) (r : Fin a) : Polynomial F :=
  Polynomial.contract a
    (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f /ₘ Polynomial.X ^ r.val)

/-- Fold a word by evaluating its component polynomials on the powered coset and combining
component `r` with the challenge coefficient `z ^ r`. -/
noncomputable def cosetFold {F : Type*} [Field F] (a N : ℕ) (g ω : F)
    (f : Fin (a * N) → F) (z : F) : Fin N → F :=
  fun i ↦ ∑ r : Fin a, z ^ r.val * (cosetComponents a N g ω f r).eval
    (poweredCosetPoints a N g ω i)

/-- The `a`-th power of a primitive `(a * N)`-th root is a primitive `N`-th root. -/
private theorem primitive_pow_left {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {ω : F} (hω : IsPrimitiveRoot ω (a * N)) :
    IsPrimitiveRoot (ω ^ a) N :=
  hω.pow (Nat.mul_pos ha hN) rfl

/-- The `N`-th power of a primitive `(a * N)`-th root is a primitive `a`-th root. -/
private theorem primitive_pow_right {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {ω : F} (hω : IsPrimitiveRoot ω (a * N)) :
    IsPrimitiveRoot (ω ^ N) a :=
  hω.pow (Nat.mul_pos ha hN) (mul_comm a N)

/-- The coset points `g * ω ^ i` for `i < a * N` are pairwise distinct. -/
private theorem injective_cosetPoints {F : Type*} [Field F] {a N : ℕ}
    {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    Function.Injective (cosetPoints a N g ω) := by
  intro i j h
  simp only [cosetPoints] at h
  have h' : ω ^ i.val = ω ^ j.val := mul_left_cancel₀ hg h
  have hval : i.val = j.val := hω.pow_inj i.2 j.2 h'
  exact Fin.ext hval

/-- The powered coset points `(g * ω ^ i) ^ a` for `i < N` are pairwise distinct. -/
private theorem injective_poweredCosetPoints {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    Function.Injective (poweredCosetPoints a N g ω) := by
  intro i j h
  simp only [poweredCosetPoints, mul_pow] at h
  have hga : g ^ a ≠ 0 := pow_ne_zero a hg
  have h' : (ω ^ i.val) ^ a = (ω ^ j.val) ^ a := mul_left_cancel₀ hga h
  rw [pow_right_comm ω i.val a, pow_right_comm ω j.val a] at h'
  have hval : i.val = j.val := (primitive_pow_left ha hN hω).pow_inj i.2 j.2 h'
  exact Fin.ext hval

/-- The coset has `a * N` points. -/
private theorem ncard_cosetPoints {F : Type*} [Field F] {a N : ℕ}
    {g ω : F} (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (a * N)) :
    (Set.range (cosetPoints a N g ω)).ncard = a * N := by
  rw [Set.ncard_range_of_injective (injective_cosetPoints hg hω), Nat.card_fin]

/-- The powered coset has `N` points. -/
private theorem ncard_poweredCosetPoints {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    (Set.range (poweredCosetPoints a N g ω)).ncard = N := by
  rw [Set.ncard_range_of_injective (injective_poweredCosetPoints ha hN hg hω),
    Nat.card_fin]

/-- The powered coset is the image of the coset under `x ↦ x ^ a`. -/
private theorem range_poweredCosetPoints {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {g ω : F}
    (hω : IsPrimitiveRoot ω (a * N)) :
    Set.range (poweredCosetPoints a N g ω)
      = (fun x : F ↦ x ^ a) '' Set.range (cosetPoints a N g ω) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    have hiN : i.val < a * N := lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left N ha)
    exact ⟨_, ⟨⟨i.val, hiN⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    refine ⟨⟨i.val % N, Nat.mod_lt _ hN⟩, ?_⟩
    have hdiv : i.val * a = (a * N) * (i.val / N) + (i.val % N) * a := by
      conv_lhs => rw [← Nat.div_add_mod i.val N]
      ring
    have hpow : ω ^ (i.val * a) = ω ^ ((i.val % N) * a) := by
      rw [hdiv, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    change (g * ω ^ (i.val % N)) ^ a = (g * ω ^ i.val) ^ a
    rw [mul_pow, mul_pow]
    congr 1
    rw [← pow_mul, ← pow_mul]
    exact hpow.symm

/-- Each fiber `y * ω ^ (j * N)`, `j < a`, has `a` distinct points. -/
private theorem injective_fiber {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (y : F)
    (hy : y ∈ Set.range (cosetPoints a N g ω)) :
    Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) := by
  obtain ⟨t, rfl⟩ := hy
  have hy0 : cosetPoints a N g ω t ≠ 0 := by
    simp only [cosetPoints, ne_eq, mul_eq_zero, not_or]
    exact ⟨hg, pow_ne_zero _ (hω.ne_zero (Nat.mul_ne_zero ha.ne' hN.ne'))⟩
  intro j₁ j₂ h
  simp only at h
  have h' : ω ^ (j₁.val * N) = ω ^ (j₂.val * N) := mul_left_cancel₀ hy0 h
  have e1 : (ω ^ N) ^ j₁.val = ω ^ (j₁.val * N) := by
    rw [← pow_mul, mul_comm N j₁.val]
  have e2 : (ω ^ N) ^ j₂.val = ω ^ (j₂.val * N) := by
    rw [← pow_mul, mul_comm N j₂.val]
  have h'' : (ω ^ N) ^ j₁.val = (ω ^ N) ^ j₂.val := by rw [e1, e2]; exact h'
  have hval : j₁.val = j₂.val :=
    (primitive_pow_right ha hN hω).pow_inj j₁.2 j₂.2 h''
  exact Fin.ext hval

/-- The fiber above `y ^ a` is exactly `y * ω ^ (j * N)` for `j < a`. -/
private theorem fiber_eq_range {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (y : F)
    (hy : y ∈ Set.range (cosetPoints a N g ω)) :
    {x : F | x ∈ Set.range (cosetPoints a N g ω) ∧ x ^ a = y ^ a} =
      Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N)) := by
  obtain ⟨t, rfl⟩ := hy
  have hω0 : ω ≠ 0 := hω.ne_zero (Nat.mul_ne_zero ha.ne' hN.ne')
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hxa⟩
    simp only [cosetPoints, mul_pow] at hxa
    have hga : g ^ a ≠ 0 := pow_ne_zero a hg
    have hpow0 : (ω ^ s.val) ^ a = (ω ^ t.val) ^ a := mul_left_cancel₀ hga hxa
    rw [← pow_mul, ← pow_mul, pow_mul', pow_mul'] at hpow0
    have hcan : ∀ u : ℕ, (ω ^ a) ^ u ≠ 0 :=
      fun u => pow_ne_zero u (pow_ne_zero a hω0)
    rcases le_total s.val t.val with hle | hle
    · -- `s ≤ t`: write `t - s = q * N` and take `j = a - q`.
      have h1 : (ω ^ a) ^ (t.val - s.val) = 1 := by
        have h2 := hpow0
        rw [← Nat.add_sub_cancel' hle, pow_add] at h2
        have h3 : (ω ^ a) ^ s.val * (ω ^ a) ^ (t.val - s.val)
            = (ω ^ a) ^ s.val * 1 := by
          rw [← h2, mul_one]
        exact mul_left_cancel₀ (hcan s.val) h3
      have hdvd : N ∣ t.val - s.val :=
        (primitive_pow_left ha hN hω).dvd_of_pow_eq_one _ h1
      obtain ⟨q, hq⟩ := hdvd
      have hqN : q * N = t.val - s.val := by rw [hq, mul_comm q N]
      have hqd : q * N < a * N := by
        have hs_lt : t.val - s.val < a * N := lt_of_le_of_lt (Nat.sub_le _ _) t.2
        omega
      have hq : q < a := by
        by_contra hcon
        have hcon' : a ≤ q := not_lt.mp hcon
        have hle2 : a * N ≤ q * N := by gcongr
        omega
      by_cases hq0 : q = 0
      · subst hq0
        rw [zero_mul] at hqN
        have hts : t.val ≤ s.val := by omega
        have hst : t = s := Fin.ext (le_antisymm hts hle)
        subst hst
        refine ⟨⟨0, ha⟩, ?_⟩
        change cosetPoints a N g ω t * ω ^ ((⟨0, ha⟩ : Fin a).val * N) = _
        rw [show (⟨0, ha⟩ : Fin a).val = 0 from rfl, zero_mul, pow_zero, mul_one]
      · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        refine ⟨⟨a - q, by omega⟩, ?_⟩
        change cosetPoints a N g ω t * ω ^ ((a - q) * N)
          = cosetPoints a N g ω s
        have hexp : t.val + (a - q) * N = s.val + a * N := by
          have hsub : (a - q) * N = a * N - q * N := Nat.sub_mul a q N
          omega
        simp only [cosetPoints]
        rw [mul_assoc, ← pow_add, hexp, pow_add, hω.pow_eq_one, mul_one]
    · -- `t ≤ s`: write `s - t = q * N` and take `j = q`.
      have h1 : (ω ^ a) ^ (s.val - t.val) = 1 := by
        have h2 := hpow0
        rw [← Nat.add_sub_cancel' hle, pow_add] at h2
        have h3 : (ω ^ a) ^ t.val * (ω ^ a) ^ (s.val - t.val)
            = (ω ^ a) ^ t.val * 1 := by
          rw [h2, mul_one]
        exact mul_left_cancel₀ (hcan t.val) h3
      have hdvd : N ∣ s.val - t.val :=
        (primitive_pow_left ha hN hω).dvd_of_pow_eq_one _ h1
      obtain ⟨q, hq⟩ := hdvd
      have hqN : q * N = s.val - t.val := by rw [hq, mul_comm q N]
      have hqd : q * N < a * N := by
        have hs_lt : s.val - t.val < a * N := lt_of_le_of_lt (Nat.sub_le _ _) s.2
        omega
      have hq : q < a := by
        by_contra hcon
        have hcon' : a ≤ q := not_lt.mp hcon
        have hle2 : a * N ≤ q * N := by gcongr
        omega
      have hs : s.val = t.val + q * N := by rw [hqN, Nat.add_sub_cancel' hle]
      refine ⟨⟨q, hq⟩, ?_⟩
      change cosetPoints a N g ω t * ω ^ (q * N) = cosetPoints a N g ω s
      simp only [cosetPoints]
      rw [mul_assoc, ← pow_add, ← hs]
  · rintro ⟨j, rfl⟩
    constructor
    · refine ⟨⟨(t.val + j.val * N) % (a * N),
        Nat.mod_lt _ (Nat.mul_pos ha hN)⟩, ?_⟩
      set qq := (t.val + j.val * N) / (a * N)
      set rr := (t.val + j.val * N) % (a * N)
      have hdiv : t.val + j.val * N = (a * N) * qq + rr :=
        (Nat.div_add_mod _ _).symm
      have hpow : ω ^ (t.val + j.val * N) = ω ^ rr := by
        rw [hdiv, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      change g * ω ^ rr = cosetPoints a N g ω t * ω ^ (j.val * N)
      simp only [cosetPoints]
      rw [mul_assoc, ← pow_add, ← hpow]
    · change (cosetPoints a N g ω t * ω ^ (j.val * N)) ^ a
          = (cosetPoints a N g ω t) ^ a
      rw [mul_pow]
      have h1 : (ω ^ (j.val * N)) ^ a = 1 := by
        rw [← pow_mul]
        have hexp : (j.val * N) * a = (a * N) * j.val := by ring
        rw [hexp, pow_mul, hω.pow_eq_one, one_pow]
      rw [h1, mul_one]

/-- Dividing by `X ^ r` shifts coefficients down by `r`. -/
private theorem coeff_divByMonic_X_pow {F : Type*} [Field F] (P : Polynomial F)
    (r m : ℕ) : (P /ₘ Polynomial.X ^ r).coeff m = P.coeff (m + r) := by
  have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X ^ r)
  have hdeg : (P %ₘ Polynomial.X ^ r).degree < (m + r : ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt P (Polynomial.monic_X_pow r)
    rw [Polynomial.degree_X_pow] at hlt
    exact lt_of_lt_of_le hlt (by exact_mod_cast Nat.le_add_left r m)
  have hcoeff := congrArg (fun Q : Polynomial F => Q.coeff (m + r)) hdiv
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul] at hcoeff
  rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg, zero_add] at hcoeff
  exact hcoeff

/-- Component coefficients are every `a`-th interpolant coefficient. -/
private theorem coeff_cosetComponents {F : Type*} [Field F] {a N : ℕ} (ha : 0 < a)
    {g ω : F} (f : Fin (a * N) → F) (r : Fin a) (m : ℕ) :
    (cosetComponents a N g ω f r).coeff m
      = (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f).coeff
        (a * m + r.val) := by
  simp only [cosetComponents]
  rw [Polynomial.coeff_contract ha.ne', coeff_divByMonic_X_pow, mul_comm m a]

/-- The interpolating polynomial has degree `< a * N`. -/
private theorem degree_interpolate_coset {F : Type*} [Field F] {a N : ℕ}
    {g ω : F} (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (a * N))
    (f : Fin (a * N) → F) :
    (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f).degree < a * N := by
  have h : (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f).degree
      < Finset.card (Finset.univ : Finset (Fin (a * N))) :=
    Lagrange.degree_interpolate_lt f (injective_cosetPoints hg hω).injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The interpolating polynomial agrees with `f` on the coset. -/
private theorem eval_interpolate_coset {F : Type*} [Field F] {a N : ℕ}
    {g ω : F} (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (a * N))
    (f : Fin (a * N) → F) (i : Fin (a * N)) :
    (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f).eval
      (cosetPoints a N g ω i) = f i :=
  Lagrange.eval_interpolate_at_node f (injective_cosetPoints hg hω).injOn
    (Finset.mem_univ i)

/-- The interpolant splits into its `a` residue components. -/
private theorem interpolate_eq_sum_components {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) {g ω : F}
    (f : Fin (a * N) → F) :
    Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f
      = ∑ r : Fin a, Polynomial.X ^ r.val
        * Polynomial.expand F a (cosetComponents a N g ω f r) := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  set r₀ : Fin a := ⟨n % a, Nat.mod_lt n ha⟩
  rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)]
  · have hr_le : r₀.val ≤ n := Nat.mod_le n a
    have hsub : n - r₀.val = a * (n / a) := by
      change n - n % a = a * (n / a)
      have hdiv := Nat.div_add_mod n a
      omega
    have hdvd : a ∣ n - r₀.val := ⟨n / a, hsub⟩
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left hr_le, Polynomial.coeff_expand ha,
      ite_eq_left hdvd, coeff_cosetComponents ha f r₀]
    have hexp : a * ((n - r₀.val) / a) + r₀.val = n := by
      rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hr_le]
    rw [hexp]
  · intro r _ hrne
    by_cases hle : r.val ≤ n
    · by_cases hdvd : a ∣ n - r.val
      · exfalso
        obtain ⟨tt, htt⟩ := hdvd
        have hn : n % a = r.val := by
          have h1 : n = a * tt + r.val := by
            have h2 := Nat.sub_add_cancel hle
            omega
          rw [h1, add_comm (a * tt) r.val,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
        have hrr : r.val = r₀.val := hn.symm
        exact hrne (Fin.ext hrr)
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_left hle, Polynomial.coeff_expand ha,
          ite_eq_right hdvd]
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hle]

/-- Each component polynomial has degree `< N`. -/
private theorem degree_cosetComponents_lt {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (f : Fin (a * N) → F) (r : Fin a) :
    (cosetComponents a N g ω f r).degree < N := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_cosetComponents ha f r m]
  apply Polynomial.coeff_eq_zero_of_degree_lt
  have hdeg := degree_interpolate_coset hg hω f
  have h2 : a * N ≤ a * m + r.val := by
    have h1 : a * N ≤ a * m := by gcongr
    omega
  exact lt_of_lt_of_le hdeg (by exact_mod_cast h2)

/-- Every word is recovered from its components. -/
private theorem eval_interpolate_sum {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (f : Fin (a * N) → F) (i : Fin (a * N)) :
    f i = ∑ r : Fin a, (cosetPoints a N g ω i) ^ r.val
      * (cosetComponents a N g ω f r).eval ((cosetPoints a N g ω i) ^ a) := by
  have heval := eval_interpolate_coset hg hω f i
  have hsplit := interpolate_eq_sum_components (g := g) (ω := ω) ha f
  rw [← heval]
  conv_lhs => rw [hsplit]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.expand_eval]

/-- The components are the unique low-degree polynomials recovering `f`. -/
private theorem eq_cosetComponents_of_eval_eq {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) (hN : 0 < N) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (f : Fin (a * N) → F)
    (q : Fin a → Polynomial F) (hqdeg : ∀ r, (q r).degree < N)
    (hqeval : ∀ i, f i = ∑ r : Fin a, (cosetPoints a N g ω i) ^ r.val
      * (q r).eval ((cosetPoints a N g ω i) ^ a)) :
    q = cosetComponents a N g ω f := by
  have hq_sum : ∀ i : Fin (a * N),
      (∑ r : Fin a, Polynomial.X ^ r.val * Polynomial.expand F a (q r)).eval
        (cosetPoints a N g ω i) = f i := by
    intro i
    rw [Polynomial.eval_finsetSum, hqeval i]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.expand_eval]
  have hq_deg : Polynomial.degree (∑ r : Fin a, Polynomial.X ^ r.val
      * Polynomial.expand F a (q r)) < (↑(a * N) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hle : r.val ≤ n
    · rw [ite_eq_left hle]
      have hnat : (q r).natDegree < N := by
        by_cases h0 : q r = 0
        · rw [h0, Polynomial.natDegree_zero]; exact hN
        · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hqdeg r)
      have hEbnd : (Polynomial.expand F a (q r)).natDegree ≤ (N - 1) * a := by
        rw [Polynomial.natDegree_expand]
        have h1 : (q r).natDegree ≤ N - 1 := by omega
        gcongr
      have hN1 : 1 ≤ N := by omega
      have haN : a ≤ a * N := by
        calc a = a * 1 := (mul_one a).symm
          _ ≤ a * N := by gcongr
      have h2 : (N - 1) * a = a * N - a := by
        rw [Nat.sub_mul, one_mul, mul_comm N a]
      have hr2 := r.2
      have h1lt : a * N - a < n - r.val := by omega
      have hlt : (Polynomial.expand F a (q r)).natDegree < n - r.val :=
        calc (Polynomial.expand F a (q r)).natDegree ≤ (N - 1) * a := hEbnd
          _ = a * N - a := h2
          _ < n - r.val := h1lt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · exact ite_eq_right hle
  have hPq_eq : (∑ r : Fin a, Polynomial.X ^ r.val * Polynomial.expand F a (q r))
      = Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f := by
    refine Lagrange.eq_interpolate_of_eval_eq f
      (injective_cosetPoints hg hω).injOn ?_ fun i _ => hq_sum i
    rw [Finset.card_univ, Fintype.card_fin]
    exact hq_deg
  funext r
  ext m
  have hextract : (q r).coeff m
      = (∑ s : Fin a, Polynomial.X ^ s.val * Polynomial.expand F a (q s)).coeff
        (a * m + r.val) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · have hr_le : r.val ≤ a * m + r.val := Nat.le_add_left r.val (a * m)
      have hsub : a * m + r.val - r.val = a * m := by omega
      have hdvd : a ∣ a * m + r.val - r.val := by
        rw [hsub]; exact Nat.dvd_mul_right a m
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left hr_le, Polynomial.coeff_expand ha,
        ite_eq_left hdvd]
      congr 1
      rw [hsub]
      exact (Nat.mul_div_cancel_left m ha).symm
    · intro s _ hsne
      by_cases hle : s.val ≤ a * m + r.val
      · by_cases hdvd : a ∣ a * m + r.val - s.val
        · exfalso
          obtain ⟨tt, htt⟩ := hdvd
          have h1 : a * m + r.val = a * tt + s.val := by
            have h2 := Nat.sub_add_cancel hle
            omega
          have e1 : (a * m + r.val) % a = r.val := by
            rw [add_comm (a * m) r.val, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt r.2]
          have e2 : (a * tt + s.val) % a = s.val := by
            rw [add_comm (a * tt) s.val, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt s.2]
          rw [h1] at e1
          rw [e2] at e1
          exact hsne (Fin.ext e1)
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_left hle, Polynomial.coeff_expand ha,
            ite_eq_right hdvd]
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hle]
  rw [hextract, hPq_eq, coeff_cosetComponents ha f r m]

/-- Component values are the inverse DFT on each fiber. -/
private theorem eval_cosetComponents_eq_invDFT {F : Type*} [Field F]
    {a N : ℕ} (ha : 0 < a) (hN : 0 < N) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (f : Fin (a * N) → F)
    (i : Fin N) (r : Fin a) :
    (cosetComponents a N g ω f r).eval (poweredCosetPoints a N g ω i)
      = (a : F)⁻¹ * ∑ j : Fin a,
        ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
          * f (finProdFinEquiv (j, i)) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (Nat.mul_ne_zero ha.ne' hN.ne')
  have haF0 : (a : F) ≠ 0 := by
    have hcast :=
      (@IsPrimitiveRoot.neZero' F _ _ _ _ ⟨Nat.mul_ne_zero ha.ne' hN.ne'⟩ hω).out
    rw [Nat.cast_mul] at hcast
    exact (mul_ne_zero_iff.mp hcast).1
  have hζ := primitive_pow_right ha hN hω
  have hζa : (ω ^ N) ^ a = 1 := by
    rw [← pow_mul, mul_comm N a, hω.pow_eq_one]
  have hy0 : g * ω ^ i.val ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hω0)
  have heval : ∀ j : Fin a, (finProdFinEquiv (j, i)).val = i.val + N * j.val :=
    fun j => rfl
  have hαe : ∀ j : Fin a, cosetPoints a N g ω (finProdFinEquiv (j, i))
      = (g * ω ^ i.val) * (ω ^ N) ^ j.val := by
    intro j
    simp only [cosetPoints]
    rw [heval j, pow_add, mul_assoc]
    congr 1
    congr 1
    exact pow_mul ω N j.val
  have hβe : ∀ j : Fin a, (cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ a
      = poweredCosetPoints a N g ω i := by
    intro j
    have h1 : ((ω ^ N) ^ j.val) ^ a = 1 := by
      rw [← pow_mul (ω ^ N) j.val a, ← pow_mul ω N (j.val * a)]
      have hexp : N * (j.val * a) = (a * N) * j.val := by ring
      rw [hexp, pow_mul, hω.pow_eq_one, one_pow]
    simp only [poweredCosetPoints]
    rw [hαe j, mul_pow, h1, mul_one]
  have hexpand : ∀ j : Fin a, f (finProdFinEquiv (j, i))
      = ∑ s : Fin a, (cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ s.val
        * (cosetComponents a N g ω f s).eval (poweredCosetPoints a N g ω i) := by
    intro j
    have h := eval_interpolate_sum ha hg hω f (finProdFinEquiv (j, i))
    rwa [hβe j] at h
  have hfactor_js : ∀ j s : Fin a,
      ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
        * (cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ s.val
      = (((g * ω ^ i.val) ^ r.val)⁻¹ * (g * ω ^ i.val) ^ s.val)
        * ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val) ^ j.val) := by
    intro j s
    have hz1 : ((ω ^ N) ^ j.val) ^ r.val = ((ω ^ N) ^ r.val) ^ j.val :=
      pow_right_comm (ω ^ N) j.val r.val
    have hz2 : ((ω ^ N) ^ j.val) ^ s.val = ((ω ^ N) ^ s.val) ^ j.val :=
      pow_right_comm (ω ^ N) j.val s.val
    simp only [hαe j, mul_pow, mul_inv_rev, hz1, hz2, ← inv_pow]
    ring
  have hinner : ∀ s : Fin a,
      (∑ j : Fin a, ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
        * (cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ s.val)
      = ((((g * ω ^ i.val) ^ r.val)⁻¹ * (g * ω ^ i.val) ^ s.val)
        * ∑ j : Fin a, ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val) ^ j.val)) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hfactor_js j s
  have hS : (∑ j : Fin a, ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
      * f (finProdFinEquiv (j, i)))
      = ∑ s : Fin a, (∑ j : Fin a,
          ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
          * (cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ s.val)
        * (cosetComponents a N g ω f s).eval (poweredCosetPoints a N g ω i) := by
    have hfactor : ∀ j : Fin a,
        ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
          * f (finProdFinEquiv (j, i))
        = ∑ s : Fin a, ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
          * ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ s.val
            * (cosetComponents a N g ω f s).eval (poweredCosetPoints a N g ω i)) := by
      intro j
      rw [hexpand j, Finset.mul_sum]
    trans ∑ j : Fin a, ∑ s : Fin a,
      ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
        * ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ s.val
          * (cosetComponents a N g ω f s).eval (poweredCosetPoints a N g ω i))
    · exact Finset.sum_congr rfl (fun j _ => hfactor j)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
  have hS2 : (∑ j : Fin a, ((cosetPoints a N g ω (finProdFinEquiv (j, i))) ^ r.val)⁻¹
      * f (finProdFinEquiv (j, i)))
      = ∑ s : Fin a, (((((g * ω ^ i.val) ^ r.val)⁻¹ * (g * ω ^ i.val) ^ s.val)
        * ∑ j : Fin a, ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val) ^ j.val))
        * (cosetComponents a N g ω f s).eval (poweredCosetPoints a N g ω i)) := by
    rw [hS]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hinner s]
  have hGr : (∑ j : Fin a, ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ r.val) ^ j.val)) = a := by
    have hw1 : ((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ r.val = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hω0))
    simp only [hw1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hG0 : ∀ s : Fin a, s ≠ r →
      (∑ j : Fin a, ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val) ^ j.val)) = 0 := by
    intro s hsne
    have hw_pow : ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val)) ^ a = 1 := by
      rw [mul_pow]
      have e1 : ((((ω ^ N) ^ r.val)⁻¹)) ^ a = 1 := by
        rw [inv_pow, pow_right_comm, hζa, one_pow, inv_one]
      have e2 : ((ω ^ N) ^ s.val) ^ a = 1 := by
        rw [pow_right_comm, hζa, one_pow]
      rw [e1, e2, mul_one]
    have hw_ne : (((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val) ≠ 1 := by
      intro hw1
      have hzr : (ω ^ N) ^ r.val ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hω0)
      have heq : (ω ^ N) ^ s.val = (ω ^ N) ^ r.val := by
        have h := congrArg (((ω ^ N) ^ r.val) * ·) hw1
        rwa [mul_inv_cancel_left₀ hzr, mul_one] at h
      exact hsne (Fin.ext (hζ.pow_inj s.2 r.2 heq))
    rw [Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val)) a
    rw [hw_pow, sub_self] at hgeom
    rcases mul_eq_zero.mp hgeom with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hw_ne
  have hS3 : (∑ s : Fin a, (((((g * ω ^ i.val) ^ r.val)⁻¹ * (g * ω ^ i.val) ^ s.val)
      * ∑ j : Fin a, ((((ω ^ N) ^ r.val)⁻¹ * (ω ^ N) ^ s.val) ^ j.val))
      * (cosetComponents a N g ω f s).eval (poweredCosetPoints a N g ω i)))
      = (a : F) * (cosetComponents a N g ω f r).eval
        (poweredCosetPoints a N g ω i) := by
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · have hCr : ((g * ω ^ i.val) ^ r.val)⁻¹ * (g * ω ^ i.val) ^ r.val = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hy0)
      rw [hCr, hGr, one_mul]
    · intro s _ hsne
      have hGs0 := hG0 s hsne
      rw [hGs0, mul_zero, zero_mul]
  rw [hS2, hS3, inv_mul_cancel_left₀ haF0]

/-- Codewords have low-degree components and fold to codewords. -/
private theorem codeword_fold_mem {F : Type*} [Field F] {a N : ℕ}
    (ha : 0 < a) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) (f : Fin (a * N) → F)
    (k : ℕ) (hk : k ≤ N) (hf : f ∈ code (cosetPoints a N g ω) (a * k)) :
    (∀ r, (cosetComponents a N g ω f r).degree < k) ∧
    ∀ z : F, cosetFold a N g ω f z ∈ code (poweredCosetPoints a N g ω) k := by
  obtain ⟨p, hpdeg, hpf⟩ := mem_code.mp hf
  have hPp : Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f = p := by
    symm
    refine Lagrange.eq_interpolate_of_eval_eq f
      (injective_cosetPoints hg hω).injOn ?_ ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      have h2 : a * k ≤ a * N := by gcongr
      exact lt_of_lt_of_le hpdeg (by exact_mod_cast h2)
    · intro i _
      exact congrFun hpf i
  have hcomp : ∀ r : Fin a, (cosetComponents a N g ω f r).degree < k := by
    intro r
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_cosetComponents ha f r m, hPp]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    have h2 : a * k ≤ a * m + r.val := by
      have h1 : a * k ≤ a * m := by gcongr
      omega
    exact lt_of_lt_of_le hpdeg (by exact_mod_cast h2)
  refine ⟨hcomp, fun z => ?_⟩
  have hQ : cosetFold a N g ω f z
      = encode (poweredCosetPoints a N g ω)
        (∑ r : Fin a, Polynomial.C (z ^ r.val) * cosetComponents a N g ω f r) := by
    funext i
    simp only [cosetFold, encode]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hQdeg : (∑ r : Fin a, Polynomial.C (z ^ r.val)
      * cosetComponents a N g ω f r).degree < k := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Polynomial.coeff_C_mul]
    have h0 : (cosetComponents a N g ω f r).coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (hcomp r) (by exact_mod_cast hn))
    rw [h0, mul_zero]
  rw [hQ]
  exact encode_mem_code _ hQdeg

/-- **Reed–Solomon folding over multiplicative cosets, over an arbitrary field.** Let `a`
and `N` be positive, `g` nonzero, and `ω` a primitive `(a * N)`-th root of unity. Then
the coset counts, fiber description, code dimensions, component bounds with
reconstruction and uniqueness, the inverse-DFT formula, and folding of codewords hold
exactly as in `coset_folding` below. The extension of that finite-field result to
arbitrary fields is derived here. -/
public theorem coset_folding_of_field {F : Type*} [Field F] (a N : ℕ)
    (ha : 0 < a) (hN : 0 < N) (g ω : F) (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    let α := cosetPoints a N g ω
    let β := poweredCosetPoints a N g ω
    Function.Injective α ∧
    (Set.range α).ncard = a * N ∧
    Function.Injective β ∧
    Set.range β = (fun x : F ↦ x ^ a) '' Set.range α ∧
    (Set.range β).ncard = N ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) ∧
      {x : F | x ∈ Set.range α ∧ x ^ a = y ^ a} =
        Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N))) ∧
    (∀ k : ℕ, k ≤ N →
      Module.finrank F (code α (a * k)) = a * k ∧
      Module.finrank F (code β k) = k) ∧
    ∀ f : Fin (a * N) → F,
      let c := cosetComponents a N g ω f
      (∀ r, (c r).degree < N) ∧
      (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a)) ∧
      (∀ (i : Fin N) (r : Fin a),
        (c r).eval (β i) = (a : F)⁻¹ * ∑ j : Fin a,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin a → Polynomial F,
        (∀ r, (q r).degree < N) →
        (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (q r).eval (α i ^ a)) → q = c) ∧
      (∀ k : ℕ, k ≤ N → f ∈ code α (a * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : F, cosetFold a N g ω f z ∈ code β k)
    := by
  intro α β
  have hinjα := injective_cosetPoints hg hω
  have hcardα := ncard_cosetPoints hg hω
  have hinjβ := injective_poweredCosetPoints ha hN hg hω
  have himgβ := range_poweredCosetPoints (g := g) ha hN hω
  have hcardβ := ncard_poweredCosetPoints ha hN hg hω
  have hfib : ∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) ∧
      {x : F | x ∈ Set.range α ∧ x ^ a = y ^ a} =
        Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N)) := by
    intro y hy
    exact ⟨injective_fiber ha hN hg hω y hy, fiber_eq_range ha hN hg hω y hy⟩
  have hfin : ∀ k : ℕ, k ≤ N →
      Module.finrank F (code α (a * k)) = a * k ∧
      Module.finrank F (code β k) = k := by
    intro k hk
    have hle : a * k ≤ a * N := by gcongr
    exact ⟨finrank_code hinjα hle, finrank_code hinjβ hk⟩
  have hcomp : ∀ f : Fin (a * N) → F,
      let c := cosetComponents a N g ω f
      (∀ r, (c r).degree < N) ∧
      (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a)) ∧
      (∀ (i : Fin N) (r : Fin a),
        (c r).eval (β i) = (a : F)⁻¹ * ∑ j : Fin a,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin a → Polynomial F,
        (∀ r, (q r).degree < N) →
        (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (q r).eval (α i ^ a)) → q = c) ∧
      (∀ k : ℕ, k ≤ N → f ∈ code α (a * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : F, cosetFold a N g ω f z ∈ code β k) := by
    intro f c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun r => degree_cosetComponents_lt ha hg hω f r
    · exact fun i => eval_interpolate_sum ha hg hω f i
    · exact fun i r => eval_cosetComponents_eq_invDFT ha hN hg hω f i r
    · intro q hqdeg hqeval
      exact eq_cosetComponents_of_eval_eq ha hN hg hω f q hqdeg hqeval
    · intro k hk hf
      exact codeword_fold_mem ha hg hω f k hk hf
  exact ⟨hinjα, hcardα, hinjβ, himgβ, hcardβ, hfib, hfin, hcomp⟩

/-- **Reed–Solomon folding over multiplicative cosets.** Over a finite field, let `a` and `N`
be positive, `g` nonzero, and `ω` a primitive `(a * N)`-th root. The coset `D = g⟨ω⟩` has
`a * N` points and its powered coset `Dᵃ` has `N` points. Each fiber above `y ^ a` consists
of the `a` distinct points `y * ω ^ (j * N)`.

Every word on `D` has unique component polynomials of degree `< N` satisfying
`f(x) = ∑ r, x ^ r * fᵣ(x ^ a)`. Their values are the inverse DFT on each fiber, and this
identity recovers the original word. The degree bound specifies the unique polynomial
representatives of the component words. Folding combines them as `∑ r, z ^ r * fᵣ`.
For `k ≤ N`, the Reed–Solomon codes have dimensions `a * k` and `k`, respectively;
every codeword in the former has components of degree `< k` and folds into the latter
for every challenge `z`.

Source: E. Ben-Sasson, I. Bentov, Y. Horesh and M. Riabzev,
"Fast Reed–Solomon Interactive Oracle Proofs of Proximity", ICALP 2018. -/
public theorem coset_folding {F : Type*} [Field F] [Finite F] (a N : ℕ)
    (ha : 0 < a) (hN : 0 < N) (g ω : F) (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    let α := cosetPoints a N g ω
    let β := poweredCosetPoints a N g ω
    Function.Injective α ∧
    (Set.range α).ncard = a * N ∧
    Function.Injective β ∧
    Set.range β = (fun x : F ↦ x ^ a) '' Set.range α ∧
    (Set.range β).ncard = N ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) ∧
      {x : F | x ∈ Set.range α ∧ x ^ a = y ^ a} =
        Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N))) ∧
    (∀ k : ℕ, k ≤ N →
      Module.finrank F (code α (a * k)) = a * k ∧
      Module.finrank F (code β k) = k) ∧
    ∀ f : Fin (a * N) → F,
      let c := cosetComponents a N g ω f
      (∀ r, (c r).degree < N) ∧
      (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a)) ∧
      (∀ (i : Fin N) (r : Fin a),
        (c r).eval (β i) = (a : F)⁻¹ * ∑ j : Fin a,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin a → Polynomial F,
        (∀ r, (q r).degree < N) →
        (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (q r).eval (α i ^ a)) → q = c) ∧
      (∀ k : ℕ, k ≤ N → f ∈ code α (a * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : F, cosetFold a N g ω f z ∈ code β k)
    := by
  exact coset_folding_of_field a N ha hN g ω hg hω

end Cslib.CodingTheory.ReedSolomon

end
