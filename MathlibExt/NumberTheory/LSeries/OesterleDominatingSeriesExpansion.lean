/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.LSeries.CoprimeRepresentationCount
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Expanding the dominating series of `J(U*)`

For a finite set `R` of positive definite forms `q = (a, b, c)`, let `b_n` and `b⁰_n` be the
coefficients of `B(s) = Σ_q (a(q)^{-s} + Σ_{(m, n), n ≥ 1, gcd(m, n) = 1} q(m, n)^{-s})` and of
`Σ_q a(q)^{-s}`, let `z_n` be those of `ζ(2s)²`, and let `φ = z ⍟ e` with
`e_n = (b ⍟ b)_n - [n < U] (b⁰ ⍟ b⁰)_n`. For `Re s > 1`, `Σ φ_n n^{-s}` converges absolutely and
equals `Σ_{q, q'} ([a a' ≥ U] a^{-s} a'^{-s} ζ(2s)² + a^{-s} ζ(2s) L_{q'}(s) +
a'^{-s} ζ(2s) L_q(s) + L_q(s) L_{q'}(s))`, where `L_q(s) = Σ_{(m, n), n ≥ 1} q(m, n)^{-s}`.

## Proof

`Σ φ_n n^{-s} = ζ(2s)² (B(s)² - Σ_{a a' < U} a^{-s} a'^{-s})` by `LSeries_convolution'`, and
`ζ(2s) (a^{-s} + Σ_{gcd = 1} q^{-s}) = a^{-s} ζ(2s) + L_q(s)` is
`MetaMathlibExt.zeta_mul_LSeries_coprimeRepresentationCount`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex
open scoped LSeries.notation

/-- For a finite set `R` of triples `q = (a, b, c)`, `b⁰_n` is the number of `q ∈ R` with
`a(q) = n`. When every leading coefficient `a(q)` is positive, the `b⁰_n` with `n ≥ 1` are the
coefficients of `Σ_{q ∈ R} a(q)^{-s}`. -/
noncomputable def reducedFormsFirstCoeffs (R : Finset (ℤ × ℤ × ℤ)) (n : ℕ) : ℝ :=
  ∑ q ∈ R, if q.1 = (n : ℤ) then 1 else 0

/-- The number `b_n`: `b⁰_n` plus, summed over `q ∈ R`, the number of pairs `(x, y)` of coprime
integers with `y > 0` and `q(x, y) = n`; an infinite set of such pairs counts as zero
(`Nat.card`). For positive-definite integral forms (`a > 0` and `b² - 4ac < 0`) every such set
is finite, and the `b_n` are the coefficients of
`B(s) = Σ_{q ∈ R} (a(q)^{-s} + Σ_{(m, n), n ≥ 1, gcd(m, n) = 1} q(m, n)^{-s})`. -/
noncomputable def reducedFormsCoeffs (R : Finset (ℤ × ℤ × ℤ)) (n : ℕ) : ℝ :=
  reducedFormsFirstCoeffs R n + ∑ q ∈ R, (Nat.card {p : ℤ × ℤ //
    0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ)

/-- The coefficients `z_n` of `ζ(2s)²`: the Dirichlet convolution of the indicator of the squares
with itself. -/
noncomputable def zetaTwoSqCoeffs : ℕ → ℝ :=
  (fun n => if IsSquare n then (1 : ℝ) else 0) ⍟ (fun n => if IsSquare n then (1 : ℝ) else 0)

namespace OesterleDominatingSeriesExpansion

-- Casting a convolution of real sequences.
private theorem ofReal_convolution (f g : ℕ → ℝ) :
    (fun n => (((f ⍟ g) n : ℝ) : ℂ)) = (fun n => (f n : ℂ)) ⍟ (fun n => (g n : ℂ)) := by
  funext n
  simp only [LSeries.convolution_def, ofReal_sum, ofReal_mul]

/-- `Σ_{n square} n^{-s} = ζ(2s)` for `Re s > 1/2`: the terms of the L-series of the indicator of
the squares sum to `ζ(2s)`. -/
theorem hasSum_squares {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (LSeries.term (fun n => ((if IsSquare n then (1 : ℝ) else 0 : ℝ) : ℂ)) s)
      (riemannZeta (2 * s)) := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  set g : ℕ → ℕ := fun k => (k + 1) ^ 2
  have hg : Function.Injective g := fun k l h => by
    simpa using (Nat.pow_left_injective (by norm_num : 2 ≠ 0) h)
  rw [← hg.hasSum_iff]
  · have hval : ∀ k : ℕ, (LSeries.term (fun n => ((if IsSquare n then (1 : ℝ) else 0 : ℝ) : ℂ)) s
        ∘ g) k = 1 / ((k : ℂ) + 1) ^ (2 * s) := by
      intro k
      have hk : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Function.comp_apply, g, LSeries.term_def, pow_eq_zero_iff, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, Nat.succ_ne_zero, ite_false,
        show IsSquare ((k + 1) ^ 2) from ⟨k + 1, sq _⟩, ite_true, ofReal_one]
      rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Nat.cast_pow, sq,
        natCast_mul_natCast_cpow, two_mul, cpow_add _ _ hk]
    rw [funext hval]
    have hsum : Summable fun k : ℕ => 1 / ((k : ℂ) + 1) ^ (2 * s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h2s)
      simpa using this
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2s]
    exact hsum.hasSum
  · intro n hn
    rw [LSeries.term_def]
    split_ifs with h0 hsq
    · rfl
    · exfalso
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simpa using hr)
      exact hn ⟨r - 1, by simp only [g]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), hr, sq]⟩
    · simp

-- The indicator of `n = x`.
private def ind (x : ℤ) (n : ℕ) : ℂ := if x = (n : ℤ) then 1 else 0

-- `Σ ind_x(n) n^{-s} = x^{-s}` for `x > 0`.
private theorem hasSum_ind {x : ℤ} (hx : 0 < x) (s : ℂ) :
    HasSum (LSeries.term (ind x) s) ((x : ℂ) ^ (-s)) := by
  have hxn : x = ((x.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hx.le).symm
  have hx0 : x.toNat ≠ 0 := by omega
  convert hasSum_single x.toNat (f := LSeries.term (ind x) s) (fun n hn => by
    rw [LSeries.term_def]
    split_ifs with h0
    · rfl
    · simp only [ind, show x ≠ (n : ℤ) by omega, ↓reduceIte, zero_div]) using 1
  have h1 : ind x x.toNat = 1 := by simp [ind, Int.toNat_of_nonneg hx.le]
  rw [LSeries.term_of_ne_zero hx0, h1, one_div, ← cpow_neg]
  congr 1
  exact_mod_cast hxn

private theorem LSeriesSummable_ind {x : ℤ} (hx : 0 < x) (s : ℂ) : LSeriesSummable (ind x) s :=
  (hasSum_ind hx s).summable

private theorem LSeries_ind {x : ℤ} (hx : 0 < x) (s : ℂ) : L (ind x) s = (x : ℂ) ^ (-s) :=
  (hasSum_ind hx s).tsum_eq

-- `ind_x ⍟ ind_y = ind_{xy}` for `x, y > 0`.
private theorem ind_convolution {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    ind x ⍟ ind y = ind (x * y) := by
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  by_cases hn : x * y = (n : ℤ)
  · have hn0 : n ≠ 0 := by
      rintro rfl; simp at hn; omega
    rw [Finset.sum_eq_single (x.toNat, y.toNat)]
    · simp only [ind, Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le, ↓reduceIte, mul_one, hn]
    · rintro ⟨k, l⟩ _ hkl
      simp only [ind]
      split_ifs with h1 h2 <;> simp only [mul_one, mul_zero, one_ne_zero]
      exact hkl (by simp only [Prod.mk.injEq]; omega)
    · intro hmem
      exfalso; apply hmem
      rw [Nat.mem_divisorsAntidiagonal]
      refine ⟨?_, hn0⟩
      have h' : ((x.toNat * y.toNat : ℕ) : ℤ) = n := by
        push_cast
        rw [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le]
        exact hn
      exact_mod_cast h'
  · simp only [ind, hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun kl hkl => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hkl
    split_ifs with h1 h2 <;> simp only [mul_one, mul_zero, one_ne_zero]
    exact absurd (by rw [h1, h2]; exact_mod_cast hkl.1) hn

-- Convolution of two finite sums.
private theorem sum_convolution_sum {ι : Type*} (R : Finset ι) (f g : ι → ℕ → ℂ) :
    (∑ i ∈ R, f i) ⍟ (∑ j ∈ R, g j) = ∑ i ∈ R, ∑ j ∈ R, f i ⍟ g j := by
  funext n
  simp only [LSeries.convolution_def, Finset.sum_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

end OesterleDominatingSeriesExpansion

open OesterleDominatingSeriesExpansion

/-- **Expanding the dominating series of `J(U*)`.** Let `R` be a finite set of integral forms
`q = (a, b, c) ∈ ℤ³` with `a > 0` and `b² - 4ac < 0`, write `q(m, n) = a m² + b m n + c n²`, and let
`b_n` and `b⁰_n` be the coefficients of
$$B(s) = \sum_{q \in R} \Bigl(a(q)^{-s} + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\
  \gcd(m, n) = 1} q(m, n)^{-s}\Bigr) \quad\text{and}\quad \sum_{q \in R} a(q)^{-s},$$
and `z_n` those of `ζ(2s)²`. For real `U` let `e_n = Σ_{kl = n} b_k b_l - Σ_{kl = n} b⁰_k b⁰_l` for
`n < U` and `e_n = Σ_{kl = n} b_k b_l` for `n ≥ U`, and let `φ_n = Σ_{kl = n} z_k e_l`. Then for
`Re s > 1` the series `Σ z_n n^{-s}`, `Σ_n (Σ_{kl = n} b_k b_l) n^{-s}` and `Σ φ_n n^{-s}` converge
absolutely, and
$$\sum_{n \ge 1} \varphi_n n^{-s} = \sum_{q, q' \in R} \Bigl([a a' \ge U]\, a^{-s} a'^{-s}
  \zeta(2s)^2 + a^{-s} \zeta(2s) L_{q'}(s) + a'^{-s} \zeta(2s) L_q(s) + L_q(s) L_{q'}(s)\Bigr),$$
where `a = a(q)`, `a' = a(q')` and `L_q(s) = Σ_{(m, n) ∈ ℤ × ℤ_{≥1}} q(m, n)^{-s}`.

Here `b`, `b⁰` and `z` are `MetaMathlibExt.reducedFormsCoeffs R`,
`MetaMathlibExt.reducedFormsFirstCoeffs R` and `MetaMathlibExt.zetaTwoSqCoeffs`, `Σ_{kl = n}` is
`LSeries.convolution`, `n ≥ 1` in `L_q` is written `k + 1` for `k : ℕ`, and `ζ` is Mathlib's
`riemannZeta`. When `R` is the set of reduced forms of discriminant `-d`, `e` and `φ` are those of
`MetaMathlibExt.norm_convolution_tail_le_convolution_squared_sub_deleted`. As background, not part
of this statement: if moreover `-d` is a fundamental discriminant with `d > 4`, then `B(s)` is
`ζ_K(s)/ζ(2s)` for `K = ℚ(√-d)` and this is Oesterlé's expansion of the series `φ` of (3.4.2). For
`d = 4` the leading term of `x² + y²` and the pair `(0, 1)` both count in `b₁`, so `b₁ = 2`, while
the coefficient of `ζ_K(s)/ζ(2s)` at `1` is `1`.

Source: recomputed; Oesterlé expands `φ` in J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323,
§3.4 (p. 317), using his (1.3.1)–(1.3.2) (p. 312). -/
theorem LSeries_oesterleDominatingSeries_eq (R : Finset (ℤ × ℤ × ℤ))
    (hR : ∀ q ∈ R, 0 < q.1 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0) (U : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (zetaTwoSqCoeffs n : ℂ)) s ∧
      LSeriesSummable (fun n => ((reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) n : ℂ)) s ∧
      LSeriesSummable (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟
        reducedFormsCoeffs R) m - if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
          reducedFormsFirstCoeffs R) m else 0) n : ℝ) : ℂ)) s ∧
      L (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟
        reducedFormsCoeffs R) m - if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
          reducedFormsFirstCoeffs R) m else 0) n : ℝ) : ℂ)) s =
        ∑ q ∈ R, ∑ q' ∈ R,
          ((if U ≤ (q.1 : ℝ) * q'.1 then
              (q.1 : ℂ) ^ (-s) * (q'.1 : ℂ) ^ (-s) * riemannZeta (2 * s) ^ 2 else 0) +
            (q.1 : ℂ) ^ (-s) * riemannZeta (2 * s) * ∑' p : ℕ × ℤ, (((q'.1 : ℝ) * p.2 ^ 2 +
              q'.2.1 * p.2 * ((p.1 : ℝ) + 1) + q'.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s) +
            (q'.1 : ℂ) ^ (-s) * riemannZeta (2 * s) * ∑' p : ℕ × ℤ, (((q.1 : ℝ) * p.2 ^ 2 +
              q.2.1 * p.2 * ((p.1 : ℝ) + 1) + q.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s) +
            (∑' p : ℕ × ℤ, (((q.1 : ℝ) * p.2 ^ 2 + q.2.1 * p.2 * ((p.1 : ℝ) + 1) +
              q.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s)) *
            ∑' p : ℕ × ℤ, (((q'.1 : ℝ) * p.2 ^ 2 + q'.2.1 * p.2 * ((p.1 : ℝ) + 1) +
              q'.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s)) := by
  -- Notation.
  set Lq : ℤ × ℤ × ℤ → ℂ := fun q => ∑' p : ℕ × ℤ, (((q.1 : ℝ) * p.2 ^ 2 +
    q.2.1 * p.2 * ((p.1 : ℝ) + 1) + q.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s) with hLq
  set cnt : ℤ × ℤ × ℤ → ℕ → ℂ := fun q n => ((Nat.card {p : ℤ × ℤ //
    0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ) : ℂ) with hcnt
  set Sq : ℕ → ℂ := fun n => ((if IsSquare n then (1 : ℝ) else 0 : ℝ) : ℂ) with hSq
  set Rst : ℕ → ℂ := ∑ q ∈ R, ∑ q' ∈ R,
    (if (q.1 : ℝ) * q'.1 < U then ind (q.1 * q'.1) else 0) with hRst
  set B₀ : ℕ → ℂ := ∑ q ∈ R, ind q.1 with hB₀
  set B : ℕ → ℂ := B₀ + ∑ q ∈ R, cnt q with hB
  have hapos : ∀ q ∈ R, 0 < q.1 := fun q hq => (hR q hq).1
  -- The real sequences, cast.
  have hB₀eq : (fun n => (reducedFormsFirstCoeffs R n : ℂ)) = B₀ := by
    funext n
    simp only [reducedFormsFirstCoeffs, hB₀, Finset.sum_apply, ind, ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hBeq : (fun n => (reducedFormsCoeffs R n : ℂ)) = B := by
    funext n
    simp only [reducedFormsCoeffs, ofReal_add, ofReal_sum, hB, Pi.add_apply, Finset.sum_apply,
      hcnt]
    rw [← hB₀eq]
  have hRsteq : (fun n : ℕ => ((if (n : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
      reducedFormsFirstCoeffs R) n else 0 : ℝ) : ℂ)) = Rst := by
    funext n
    have hconv : (((reducedFormsFirstCoeffs R ⍟ reducedFormsFirstCoeffs R) n : ℝ) : ℂ) =
        ∑ q ∈ R, ∑ q' ∈ R, ind (q.1 * q'.1) n := by
      have := congrFun (ofReal_convolution (reducedFormsFirstCoeffs R)
        (reducedFormsFirstCoeffs R)) n
      rw [this, hB₀eq, hB₀, sum_convolution_sum]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun q' hq' => by
        rw [ind_convolution (hapos q hq) (hapos q' hq')]
    simp only [hRst, Finset.sum_apply]
    split_ifs with hU
    · rw [hconv]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      split_ifs with hqq
      · rfl
      · simp only [Pi.zero_apply, ind]
        split_ifs with h
        · exfalso; apply hqq; rw [show (q.1 : ℝ) * q'.1 = ((q.1 * q'.1 : ℤ) : ℝ) by push_cast; ring,
            h]; exact_mod_cast hU
        · rfl
    · rw [ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
      split_ifs with hqq
      · simp only [ind]
        split_ifs with h
        · exfalso; apply hU
          rw [show ((n : ℕ) : ℝ) = ((q.1 * q'.1 : ℤ) : ℝ) by rw [h]; push_cast; ring]
          push_cast; exact hqq
        · rfl
      · rfl
  have hφeq : (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟
      reducedFormsCoeffs R) m - if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
        reducedFormsFirstCoeffs R) m else 0) n : ℝ) : ℂ)) = (Sq ⍟ Sq) ⍟ (B ⍟ B - Rst) := by
    rw [ofReal_convolution, zetaTwoSqCoeffs, ofReal_convolution]
    congr 1
    funext m
    rw [ofReal_sub, show (((reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) m : ℝ) : ℂ) =
      (B ⍟ B) m by rw [← hBeq]; exact congrFun (ofReal_convolution _ _) m, Pi.sub_apply,
      ← congrFun hRsteq m]
  -- Summability and values.
  have hsq := hasSum_squares (s := s) (by linarith)
  have hSqS : LSeriesSummable Sq s := hsq.summable
  have hindS : ∀ q ∈ R, LSeriesSummable (ind q.1) s := fun q hq =>
    LSeriesSummable_ind (hapos q hq) s
  have hcntH := fun q (hq : q ∈ R) =>
    zeta_mul_LSeries_coprimeRepresentationCount (hR q hq).1 (hR q hq).2 hs
  have hB₀S : LSeriesSummable B₀ s := LSeriesSummable.sum hindS
  have hcntS : LSeriesSummable (∑ q ∈ R, cnt q) s :=
    LSeriesSummable.sum fun q hq => (hcntH q hq).1
  have hBS : LSeriesSummable B s := hB₀S.add hcntS
  have hRstS : LSeriesSummable Rst s := LSeriesSummable.sum fun q hq =>
    LSeriesSummable.sum fun q' hq' => by
      split_ifs
      · exact LSeriesSummable_ind (mul_pos (hapos q hq) (hapos q' hq')) s
      · exact LSeriesSummable_zero
  have hES : LSeriesSummable (B ⍟ B - Rst) s := (hBS.convolution hBS).sub hRstS
  have hZS : LSeriesSummable (Sq ⍟ Sq) s := hSqS.convolution hSqS
  have hz : LSeriesSummable (fun n => (zetaTwoSqCoeffs n : ℂ)) s := by
    rw [zetaTwoSqCoeffs, ofReal_convolution]; exact hZS
  have hbb : LSeriesSummable (fun n => ((reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) n : ℂ))
      s := by
    rw [ofReal_convolution, hBeq]; exact hBS.convolution hBS
  refine ⟨hz, hbb, hφeq ▸ hZS.convolution hES, ?_⟩
  rw [hφeq, LSeries_convolution' hZS hES, LSeries_convolution' hSqS hSqS, LSeries_sub
    (hBS.convolution hBS) hRstS, LSeries_convolution' hBS hBS,
    show L Sq s = riemannZeta (2 * s) from hsq.tsum_eq]
  have hLB : L B s = ∑ q ∈ R, ((q.1 : ℂ) ^ (-s) + L (cnt q) s) := by
    rw [hB, LSeries_add hB₀S hcntS, hB₀, LSeries_sum hindS,
      LSeries_sum fun q hq => (hcntH q hq).1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q hq => by
      rw [LSeries_ind (hapos q hq)]
  have hLR : L Rst s = ∑ q ∈ R, ∑ q' ∈ R,
      (if (q.1 : ℝ) * q'.1 < U then (q.1 : ℂ) ^ (-s) * (q'.1 : ℂ) ^ (-s) else 0) := by
    rw [hRst, LSeries_sum fun q hq => LSeriesSummable.sum fun q' hq' => by
      split_ifs
      · exact LSeriesSummable_ind (mul_pos (hapos q hq) (hapos q' hq')) s
      · exact LSeriesSummable_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [LSeries_sum fun q' hq' => by
      split_ifs
      · exact LSeriesSummable_ind (mul_pos (hapos q hq) (hapos q' hq')) s
      · exact LSeriesSummable_zero]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    split_ifs
    · rw [LSeries_ind (mul_pos (hapos q hq) (hapos q' hq')), show ((q.1 * q'.1 : ℤ) : ℂ) =
        ((q.1 : ℝ) : ℂ) * ((q'.1 : ℝ) : ℂ) by push_cast; ring,
        mul_cpow_ofReal_nonneg (by exact_mod_cast (hapos q hq).le)
          (by exact_mod_cast (hapos q' hq').le)]
      push_cast; ring
    · exact LSeries_zero ▸ rfl
  have hX : ∀ q ∈ R, riemannZeta (2 * s) * ((q.1 : ℂ) ^ (-s) + L (cnt q) s) =
      (q.1 : ℂ) ^ (-s) * riemannZeta (2 * s) + Lq q := fun q hq => (hcntH q hq).2
  rw [hLB, hLR]
  have hsqsum : riemannZeta (2 * s) * riemannZeta (2 * s) *
      ((∑ q ∈ R, ((q.1 : ℂ) ^ (-s) + L (cnt q) s)) *
        ∑ q ∈ R, ((q.1 : ℂ) ^ (-s) + L (cnt q) s)) =
      ∑ q ∈ R, ∑ q' ∈ R, ((q.1 : ℂ) ^ (-s) * riemannZeta (2 * s) + Lq q) *
        ((q'.1 : ℂ) ^ (-s) * riemannZeta (2 * s) + Lq q') := by
    rw [Finset.sum_mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    rw [← hX q hq, ← hX q' hq']; ring
  rw [mul_sub, hsqsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q' _ => ?_
  by_cases hU : U ≤ (q.1 : ℝ) * q'.1
  · simp only [show ¬((q.1 : ℝ) * q'.1 < U) from not_lt.2 hU, hU, ↓reduceIte]; ring
  · simp only [show (q.1 : ℝ) * q'.1 < U from not_le.1 hU, hU, ↓reduceIte]; ring


end MetaMathlibExt
