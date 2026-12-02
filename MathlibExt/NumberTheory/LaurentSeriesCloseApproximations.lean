/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties

/-!
# Close rational approximations to Laurent series

For an irrational Laurent series over a field, the convergent denominators bracket every
nonnegative degree. For a coprime pair `P, Q` with `Q ≠ 0`, an order of `Q * α - P` greater
than `deg Q` forces the pair to be a common nonzero constant multiple of a convergent;
the excess order gives the negative order of the next partial quotient. At equality the
pair is a combination of two consecutive convergent pairs with both constant coefficients
nonzero. The determinant argument works over any field, not only finite fields.

## References

* Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic Formal
  Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
  Lemma 3, pp. 4–6, https://math.colgate.edu/~integers/aa57/aa57.pdf#page=4.
* L. E. Baum and M. M. Sweet, *Continued fractions of algebraic power series in characteristic
  2*, Ann. of Math. 103 (1976), 593–610, Lemma 1, as cited in the preceding article.
-/

namespace MetaMathlibExt

open HahnSeries

variable {K : Type*} [Field K]

/-- **Degree bracket for Laurent convergent denominators.** For an irrational Laurent series
and any natural degree `d`, there is a convergent with denominator degree at most `d` whose
successor's denominator degree is strictly greater than `d`. -/
public theorem exists_laurentConvDen_order_bracket (α : LaurentSeries K)
    (hα : LaurentIsIrrational α) (d : ℕ) :
    ∃ n : ℕ, -(laurentConvDen α (n + 1)).order ≤ (d : ℤ) ∧
      (d : ℤ) < -(laurentConvDen α (n + 2)).order := by
  let deg (n : ℕ) := (-(laurentConvDen α (n + 1)).order).toNat
  have hstep (n : ℕ) : (laurentConvDen α (n + 2)).order < (laurentConvDen α (n + 1)).order :=
    (LaurentConvergent.denominator_step α hα n).2.2.1
  have hnonneg (n : ℕ) : 0 ≤ -(laurentConvDen α (n + 1)).order := by
    induction n with
    | zero => simp [(laurentConv_one α).2]
    | succ n ih =>
      change 0 ≤ -(laurentConvDen α (n + 2)).order
      have := hstep n
      omega
  have hdeg (n : ℕ) : (deg n : ℤ) = -(laurentConvDen α (n + 1)).order :=
    Int.toNat_of_nonneg (hnonneg n)
  have hdeg' (n : ℕ) : (deg (n + 1) : ℤ) = -(laurentConvDen α (n + 2)).order := hdeg (n + 1)
  have hmono : StrictMono deg := strictMono_nat_of_lt_succ fun n => by
    have := hstep n
    have := hdeg n
    have := hdeg' n
    omega
  have h : ∃ n, d < deg n := ⟨d + 1, (Nat.lt_succ_self d).trans_le hmono.le_apply⟩
  have hzero : deg 0 = 0 := by simp [deg, (laurentConv_one α).2]
  have hn := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he, hzero] at hn; omega
  | succ n =>
    have hn' := Nat.find_min h (show n < Nat.find h by omega)
    rw [he] at hn
    exact ⟨n, by have := hdeg n; omega, by have := hdeg' n; omega⟩

private theorem close_convergent_coefficients (α : LaurentSeries K)
    (hα : LaurentIsIrrational α) (P Q : Polynomial K) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hclose : (Q.natDegree : ℤ) ≤ (polyToLaurentInv Q * α - polyToLaurentInv P).order) :
    ∃ (n : ℕ) (c d : K), c ≠ 0 ∧
      polyToLaurentInv P =
        HahnSeries.C c * laurentConvNum α (n + 1) + HahnSeries.C d * laurentConvNum α n ∧
      polyToLaurentInv Q =
        HahnSeries.C c * laurentConvDen α (n + 1) + HahnSeries.C d * laurentConvDen α n ∧
      (d = 0 ↔ (Q.natDegree : ℤ) < (polyToLaurentInv Q * α - polyToLaurentInv P).order) ∧
      (d = 0 → (laurentPartialQuotient α (n + 1)).order =
        (Q.natDegree : ℤ) - (polyToLaurentInv Q * α - polyToLaurentInv P).order) := by
  obtain ⟨n, hlow, hhigh⟩ := exists_laurentConvDen_order_bracket α hα Q.natDegree
  obtain ⟨U, hU⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
  obtain ⟨V, hV⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
  obtain ⟨U₀, hU₀⟩ := exists_polyToLaurentInv_eq_laurentConvNum α n
  obtain ⟨V₀, hV₀⟩ := exists_polyToLaurentInv_eq_laurentConvDen α n
  obtain ⟨hVne, _, hdrop, hstep⟩ := LaurentConvergent.denominator_step α hα n
  have hV0 : V ≠ 0 := by
    intro hz
    exact hVne (by rw [← hV, hz, polyToLaurentInv_zero])
  have hVord : (laurentConvDen α (n + 1)).order = -(V.natDegree : ℤ) := by
    rw [← hV, order_polyToLaurentInv]
  have hVle : V.natDegree ≤ Q.natDegree := by omega
  have hprev : V₀ = 0 ∨ V₀.natDegree < V.natDegree := by
    cases n with
    | zero =>
      left
      apply polyToLaurentInv_injective
      rw [hV₀, (laurentConv_zero α).2, polyToLaurentInv_zero]
    | succ n =>
      right
      have h := (LaurentConvergent.denominator_step α hα n).2.2.1
      rw [← hV, ← hV₀, order_polyToLaurentInv, order_polyToLaurentInv] at h
      omega
  let E := polyToLaurentInv Q * α - polyToLaurentInv P
  let F := laurentConvDen α (n + 1) * α - laurentConvNum α (n + 1)
  let D := U * Q - V * P
  have hE : E ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
  obtain ⟨hF, hFo⟩ := LaurentConvergent.residual_order α hα (n + 1)
  have hQe : polyToLaurentInv Q ≠ 0 := by
    intro he
    exact hQ (polyToLaurentInv_injective (he.trans polyToLaurentInv_zero.symm))
  let X := laurentConvDen α (n + 1) * E
  let Y := polyToLaurentInv Q * F
  have hX : X.orderTop = ((E.order - (V.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hVne hE)]
    dsimp [X]
    rw [order_mul hVne hE, hVord]
    congr 1
    omega
  have hY : Y.orderTop =
      ((-(laurentConvDen α (n + 2)).order - (Q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hQe hF)]
    dsimp [Y]
    rw [order_mul hQe hF, order_polyToLaurentInv, hFo]
    congr 1
    change -(Q.natDegree : ℤ) + -(laurentConvDen α (n + 2)).order = _
    ring
  have hD : polyToLaurentInv D = X - Y := by
    simp only [D, X, Y, E, F, polyToLaurentInv_sub, polyToLaurentInv_mul, hU, hV]
    ring
  have hmin := min_orderTop_le_orderTop_sub (x := X) (y := Y)
  rw [← hD] at hmin
  have hYpos : (0 : WithTop ℤ) < Y.orderTop := by
    rw [hY, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact sub_pos.mpr hhigh
  have hXnonneg : (0 : WithTop ℤ) ≤ X.orderTop := by
    rw [hX, ← WithTop.coe_zero, WithTop.coe_le_coe]
    change (Q.natDegree : ℤ) ≤ E.order at hclose
    omega
  have hDnonpos (hd : D ≠ 0) : (polyToLaurentInv D).orderTop =
      ((-(D.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    have hne : polyToLaurentInv D ≠ 0 := fun hz =>
      hd (polyToLaurentInv_injective (hz.trans polyToLaurentInv_zero.symm))
    rw [← order_eq_orderTop_of_ne_zero hne, order_polyToLaurentInv]
  have hDdeg : D.natDegree = 0 := by
    by_cases hd : D = 0
    · simp [hd]
    · have h := (le_min hXnonneg hYpos.le).trans hmin
      rw [hDnonpos hd, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
      omega
  have hDzero (h : (V.natDegree : ℤ) < E.order) : D = 0 := by
    by_contra hd
    have hx : (0 : WithTop ℤ) < X.orderTop := by
      rw [hX, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      omega
    have hpos := (lt_min hx hYpos).trans_le hmin
    rw [hDnonpos hd, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos
    omega
  -- The adjacent determinant is its own inverse; Cramer's rule stays in the polynomial ring.
  let δ : Polynomial K := Polynomial.C ((-1 : K) ^ (n + 1))
  have hδ : δ * δ = 1 := by
    simp [δ, ← mul_pow]
  have hdet : U * V₀ - U₀ * V = δ := by
    apply polyToLaurentInv_injective
    rw [polyToLaurentInv_sub, polyToLaurentInv_mul, polyToLaurentInv_mul, hU, hU₀, hV, hV₀,
      show δ = Polynomial.C ((-1 : K) ^ (n + 1)) from rfl, polyToLaurentInv_C]
    rw [map_pow, map_neg, map_one]
    exact (laurentConvergent_properties α hα).2.1 n
  let A := δ * (P * V₀ - Q * U₀)
  let B := δ * D
  have hPform : P = A * U + B * U₀ := calc
    P = δ * δ * P := by rw [hδ, one_mul]
    _ = δ * (U * V₀ - U₀ * V) * P := by rw [hdet]
    _ = _ := by dsimp [A, B, D]; ring
  have hQform : Q = A * V + B * V₀ := calc
    Q = δ * δ * Q := by rw [hδ, one_mul]
    _ = δ * (U * V₀ - U₀ * V) * Q := by rw [hdet]
    _ = _ := by dsimp [A, B, D]; ring
  let d := B.coeff 0
  have hBdeg : B.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_C_mul_le _ _).trans hDdeg.le)
  have hBC : B = Polynomial.C d := Polynomial.eq_C_of_natDegree_eq_zero hBdeg
  have hd0 : d = 0 ↔ D = 0 := by
    constructor
    · intro hd
      have hB : B = 0 := by rw [hBC, hd, map_zero]
      calc
        D = δ * B := by dsimp [B]; rw [← mul_assoc, hδ, one_mul]
        _ = 0 := by rw [hB, mul_zero]
    · intro hz
      have hB : B = 0 := by simp [B, hz]
      simp [d, hB]
  have hAne : A ≠ 0 := by
    intro hz
    have h := hQform
    rw [hz, zero_mul, zero_add, hBC] at h
    rcases hprev with hzero | hlt
    · rw [hzero, mul_zero] at h
      exact hQ h
    · have hdeg := (Polynomial.natDegree_C_mul_le d V₀).trans_lt hlt
      rw [← h] at hdeg
      omega
  have hqdeg : Q.natDegree = A.natDegree + V.natDegree := by
    nth_rw 1 [hQform]
    rcases hprev with hzero | hlt
    · rw [hzero, mul_zero, add_zero, Polynomial.natDegree_mul hAne hV0]
    · rw [hBC, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_mul hAne hV0]
      exact (Polynomial.natDegree_C_mul_le d V₀).trans_lt
        (hlt.trans_le (by rw [Polynomial.natDegree_mul hAne hV0]; omega))
  have hAdeg : A.natDegree = 0 := by
    by_cases hd : D = 0
    · have hB : B = 0 := by simp [B, hd]
      rw [hB, zero_mul, add_zero] at hPform hQform
      exact Polynomial.natDegree_eq_zero_of_isUnit
        (hPQ.isUnit_of_dvd' ⟨U, hPform⟩ ⟨V, hQform⟩)
    · have hle := le_of_not_gt (mt hDzero hd)
      change (Q.natDegree : ℤ) ≤ E.order at hclose
      omega
  let c := A.coeff 0
  have hAC : A = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hAdeg
  have hc : c ≠ 0 := fun hz => hAne (by rw [hAC, hz, map_zero])
  have hPeq : polyToLaurentInv P =
      HahnSeries.C c * laurentConvNum α (n + 1) + HahnSeries.C d * laurentConvNum α n := by
    rw [hPform, hAC, hBC, polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_mul,
      polyToLaurentInv_C, polyToLaurentInv_C, hU, hU₀]
  have hQeq : polyToLaurentInv Q =
      HahnSeries.C c * laurentConvDen α (n + 1) + HahnSeries.C d * laurentConvDen α n := by
    rw [hQform, hAC, hBC, polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_mul,
      polyToLaurentInv_C, polyToLaurentInv_C, hV, hV₀]
  have hdorder (hd : d = 0) : E.order = -(laurentConvDen α (n + 2)).order := by
    rw [hd, map_zero, zero_mul, add_zero] at hPeq hQeq
    have heq : E = HahnSeries.C c * F := by
      dsimp [E, F]
      rw [hPeq, hQeq, mul_assoc, mul_sub]
    rw [heq, order_mul (HahnSeries.C_ne_zero hc) hF, hFo]
    simp [HahnSeries.C_apply, order_single hc]
  refine ⟨n, c, d, hc, hPeq, hQeq, ⟨fun h => ?_, fun h => hd0.mpr (hDzero ?_)⟩, fun h => ?_⟩
  · change (Q.natDegree : ℤ) < E.order
    rw [hdorder h]
    exact hhigh
  · change (Q.natDegree : ℤ) < E.order at h
    omega
  · change _ = (Q.natDegree : ℤ) - E.order
    have h := hdorder h
    omega

section LaurentContinuedFraction

/-- **Close rational approximations and convergents.** Let $K$ be a field and let
$\alpha \in K((x^{-1}))$ be irrational, with partial quotients $b_0, b_1, \dots$ and convergents
$P_n / Q_n$, where $P_{-1} = 1$, $Q_{-1} = 0$, $P_0 = b_0$, $Q_0 = 1$,
$P_{n+1} = b_{n+1} P_n + P_{n-1}$ and $Q_{n+1} = b_{n+1} Q_n + Q_{n-1}$. For a Laurent series
$y = \sum_m c_m x^{-m}$ let $v(y)$ be its order, the least $m$ with $c_m \ne 0$, and let
$v(0) = 0$. Let $P, Q \in K[x]$ be coprime with $Q \ne 0$.
(i) If $v(Q \alpha - P) = s + \deg Q$ for some integer $s \ge 1$, then there are $n \ge 0$ and
$c \in K \setminus \{0\}$ with $P = c P_n$, $Q = c Q_n$ and $v(b_{n+1}) = -s$.
(ii) If $v(Q \alpha - P) = \deg Q$, then there are $n \ge 0$ and $c, d \in K \setminus \{0\}$
with $P = c P_n + d P_{n-1}$ and $Q = c Q_n + d Q_{n-1}$.

With $|y| = |x|^{-v(y)}$, the hypothesis of (i) reads $|Q \alpha - P| = |x|^{-s} |Q|^{-1}$ and
its conclusion $|b_{n+1}| = |x|^s$; the hypothesis of (ii) reads $|Q \alpha - P| = |Q|^{-1}$.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Lemma 3 (generalizing Baum and Sweet, Lemma 1) (`integers-2026-A57-lem-3`). -/
public theorem laurent_eq_convergent_of_order (α : LaurentSeries K)
    (hα : LaurentIsIrrational α) (P Q : Polynomial K) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0) :
    (∀ s : ℕ, 1 ≤ s →
        (polyToLaurentInv Q * α - polyToLaurentInv P).order = s + Q.natDegree →
        ∃ (n : ℕ) (c : K), c ≠ 0 ∧
          polyToLaurentInv P = HahnSeries.C c * laurentConvNum α (n + 1) ∧
          polyToLaurentInv Q = HahnSeries.C c * laurentConvDen α (n + 1) ∧
          (laurentPartialQuotient α (n + 1)).order = -(s : ℤ)) ∧
      ((polyToLaurentInv Q * α - polyToLaurentInv P).order = Q.natDegree →
        ∃ (n : ℕ) (c d : K), c ≠ 0 ∧ d ≠ 0 ∧
          polyToLaurentInv P =
            HahnSeries.C c * laurentConvNum α (n + 1) + HahnSeries.C d * laurentConvNum α n ∧
          polyToLaurentInv Q =
            HahnSeries.C c * laurentConvDen α (n + 1) + HahnSeries.C d * laurentConvDen α n) := by
  constructor
  · intro s hs he
    obtain ⟨n, c, d, hc, hP, hQ, hzero, horder⟩ :=
      close_convergent_coefficients α hα P Q hPQ hQ (by omega)
    have hd := hzero.mpr (by omega)
    refine ⟨n, c, hc, ?_, ?_, ?_⟩
    · simpa [hd] using hP
    · simpa [hd] using hQ
    · rw [horder hd, he]
      omega
  · intro he
    obtain ⟨n, c, d, hc, hP, hQ, hzero, _⟩ :=
      close_convergent_coefficients α hα P Q hPQ hQ he.ge
    exact ⟨n, c, d, hc, fun hd => (hzero.mp hd).ne he.symm, hP, hQ⟩

end LaurentContinuedFraction

end MetaMathlibExt
