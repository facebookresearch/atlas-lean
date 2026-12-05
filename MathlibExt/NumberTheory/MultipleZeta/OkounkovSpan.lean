/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spaces of general qMZVs and the Okounkov spanning theorem

The space of general qMZVs with positive weights, degree strictly below weight, and
zero constant term in every numerator is the span of the Okounkov qMZVs whose indices
are all at least two, including the empty index. Subtracting an Okounkov numerator of
matching value at $1$ lets us divide the remainder by $X-1$ and lower the weight. The
resulting linear operations on partial sums are uniform in the cutoff, so taking the
coefficient of degree $N$ at cutoff $N+1$ transfers the inclusion to full series.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  pp. 1–41, Definition 17 and Proposition 13 (p. 24).
  <https://math.colgate.edu/~integers/y6/y6.pdf#page=24>
* Henrik Bachmann and Ulf Kühn, *A Dimension Conjecture for q-Analogues of Multiple Zeta Values*,
  in *Periods in Quantum Field Theory and Arithmetic*, Springer Proceedings in Mathematics &
  Statistics 314 (2020), pp. 237–258, Theorem 2.3 (iii).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **General qMZV of the empty index.** The general q-multiple zeta value of the empty data is
$\zeta_q(\varnothing; \varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of qMZVs. -/
public theorem qMZV_nil : qMZV [] = 1 := by
  ext N
  rw [coeff_qMZV_eq_coeff_partial [] (by simp) (Nat.lt_succ_self N), qMZVPartial_nil]

/-- **Spaces of general qMZVs.** For a natural number $d$, $\mathcal{Z}_{q,d}$ is the
$\mathbb{Q}$-subspace of the formal power series $\mathbb{Q}[[q]]$ spanned by the general qMZVs
$\zeta_q(k_1, \dots, k_r; Q_1, \dots, Q_r)$ over all $r \ge 0$, natural numbers $k_1, \dots, k_r$
and polynomials $Q_1, \dots, Q_r \in \mathbb{Q}[X]$ with $\deg Q_j + d \le k_j$ for every $j$
(the zero polynomial counting as degree $0$) and $Q_1(0) = 0$ when $r \ge 1$.

The space $\mathcal{Z}_q := \mathcal{Z}_{q,0}$ is the space of qMZVs (with $k_j \ge 0$); for
$d = 1$ the degree condition forces $k_j \ge 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of qMZVs (ii) and Definition of `𝒵_{q,d}` (after
Bachmann–Kühn). -/
public noncomputable def qMZVSpace (d : ℕ) : Submodule ℚ ℚ⟦X⟧ :=
  Submodule.span ℚ {f | ∃ kQ : List (ℕ × Polynomial ℚ),
    (∀ p ∈ kQ, p.2.natDegree + d ≤ p.1) ∧ (∀ p ∈ kQ.head?, p.2.coeff 0 = 0) ∧ f = qMZV kQ}

/-- **The constant series one lies in every space of qMZVs.** For every natural number $d$, the
constant power series $1$ lies in the $\mathbb{Q}$-span $\mathcal{Z}_{q,d}$ of the general
q-multiple zeta values $\zeta_q(k_1, \dots, k_r; Q_1, \dots, Q_r)$ with $Q_1(0) = 0$ and
$\deg Q_j + d \le k_j$ for all $j$, where the zero polynomial is given degree $0$; it is the
qMZV of the empty index.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of qMZVs (ii). -/
public theorem one_mem_qMZVSpace (d : ℕ) : (1 : ℚ⟦X⟧) ∈ qMZVSpace d :=
  Submodule.subset_span ⟨[], by simp, by simp, qMZV_nil.symm⟩

/-- **The spaces $\mathcal{Z}^\circ_{q,d}$.** For a natural number $d$, the space
$\mathcal{Z}^\circ_{q,d}$ is the $\mathbb{Q}$-linear span, in the formal power series ring
$\mathbb{Q}[[q]]$, of the general qMZVs $\zeta_q(k_1, \dots, k_r; Q_1, \dots, Q_r)$ over all
$r \ge 0$, natural numbers $k_1, \dots, k_r$ and polynomials $Q_1, \dots, Q_r \in \mathbb{Q}[X]$
such that for every $j$ we have $k_j \ge 1$, $\deg Q_j + d \le k_j$ and $Q_j(0) = 0$. Here the
zero polynomial has degree $0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of `𝒵_{q,d}` and `𝒵°_{q,d}` (after Bachmann–Kühn). -/
public noncomputable def qMZVSpaceCirc (d : ℕ) : Submodule ℚ ℚ⟦X⟧ :=
  Submodule.span ℚ {f | ∃ kQ : List (ℕ × Polynomial ℚ),
    (∀ p ∈ kQ, 1 ≤ p.1 ∧ p.2.natDegree + d ≤ p.1 ∧ p.2.coeff 0 = 0) ∧ f = qMZV kQ}

/-- **Admissible generators of the circular qMZV space.** A general qMZV belongs to
$\mathcal{Z}^\circ_{q,d}$ if each weight is positive, each numerator has zero constant
term, and its natural degree plus $d$ is at most the corresponding weight. -/
public theorem qMZV_mem_qMZVSpaceCirc (d : ℕ) (w : List (ℕ × Polynomial ℚ))
    (hw : ∀ p ∈ w, 1 ≤ p.1 ∧ p.2.natDegree + d ≤ p.1 ∧ p.2.coeff 0 = 0) :
    qMZV w ∈ qMZVSpaceCirc d :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- **The constant $1$ lies in $\mathcal{Z}^\circ_{q,d}$.** For every natural number $d$, the
constant power series $1$ (the qMZV of the empty index) lies in
the space $\mathcal{Z}^\circ_{q,d}$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of `𝒵°_{q,d}`. -/
public theorem one_mem_qMZVSpaceCirc (d : ℕ) : (1 : ℚ⟦X⟧) ∈ qMZVSpaceCirc d :=
  Submodule.subset_span ⟨[], by simp, qMZV_nil.symm⟩

/-- **$\mathcal{Z}^\circ_{q,d}$ is contained in $\mathcal{Z}_{q,d}$.** For every natural number
$d$, the space $\mathcal{Z}^\circ_{q,d}$ is a subspace of $\mathcal{Z}_{q,d}$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of `𝒵°_{q,d}` (a subspace of `𝒵_{q,d}`). -/
public theorem qMZVSpaceCirc_le_qMZVSpace (d : ℕ) : qMZVSpaceCirc d ≤ qMZVSpace d := by
  refine Submodule.span_mono ?_
  rintro f ⟨kQ, h, rfl⟩
  exact ⟨kQ, fun p hp => (h p hp).2.1,
    fun p hp => (h p (List.mem_of_mem_head? hp)).2.2, rfl⟩

/-- **Okounkov polynomials.** For $k \in \mathbb{N}$, the Okounkov polynomial
$p_k \in \mathbb{Q}[X]$ is $p_k(X) = X^{k/2}$ if $k$ is even and $p_k(X) = X^{(k-1)/2}(1 + X)$ if
$k$ is odd.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Okounkov qMZVs. -/
public noncomputable def okounkovPoly (k : ℕ) : Polynomial ℚ :=
  if k % 2 = 0 then Polynomial.X ^ (k / 2) else Polynomial.X ^ ((k - 1) / 2) * (1 + Polynomial.X)

/-- **The Okounkov polynomials $p_2$ and $p_3$.** The Okounkov polynomials of index $2$ and $3$
are $p_2(X) = X$ and $p_3(X) = X(1 + X)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Okounkov qMZVs. -/
public theorem okounkovPoly_two_three :
    okounkovPoly 2 = Polynomial.X ∧ okounkovPoly 3 = Polynomial.X * (1 + Polynomial.X) := by
  simp [okounkovPoly]

/-- **Okounkov $q$-multiple zeta values.** For a natural number $k$ let $p_k$ be Okounkov's
polynomial: $p_k(X) = X^{k/2}$ if $k$ is even and $p_k(X) = X^{(k-1)/2}(1 + X)$ if $k$ is odd.
For an index $(k_1, \dots, k_r)$ of natural numbers, the Okounkov qMZV is the general qMZV
$\zeta_q^{\mathrm{Oko}}(k_1, \dots, k_r) = \zeta_q(k_1, \dots, k_r; p_{k_1}, \dots, p_{k_r})$,
a formal power series in $q$ over $\mathbb{Q}$.

The paper uses it only for indices with every $k_i \ge 2$; for other indices the value is a
placeholder.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Okounkov qMZVs. -/
public noncomputable def okounkovQMZV (k : List ℕ) : ℚ⟦X⟧ :=
  qMZV (k.map fun k => (k, okounkovPoly k))

/-- **Okounkov qMZV of the empty index.** The Okounkov $q$-multiple zeta value of the empty
index is $1$: $\zeta_q^{\mathrm{Oko}}(\varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Okounkov qMZVs. -/
public theorem okounkovQMZV_nil : okounkovQMZV [] = 1 := qMZV_nil

open Polynomial in
private theorem okounkovPoly_spec {k : ℕ} (hk : 2 ≤ k) :
    (okounkovPoly k).natDegree < k ∧ (okounkovPoly k).coeff 0 = 0 ∧
      (okounkovPoly k).eval 1 ≠ 0 := by
  rw [okounkovPoly]
  split
  · exact ⟨by rw [natDegree_X_pow]; omega,
      by simp [coeff_zero_eq_eval_zero, zero_pow (by omega : k / 2 ≠ 0)], by simp⟩
  · rename_i hodd
    have hle : (1 + (Polynomial.X : ℚ[X])).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    refine ⟨(natDegree_mul_le_of_le (by rw [natDegree_X_pow]) hle).trans_lt ?_, ?_, ?_⟩
    · omega
    · simp [coeff_zero_eq_eval_zero, zero_pow (by omega : (k - 1) / 2 ≠ 0)]
    · norm_num

open Polynomial in
private theorem okounkovPoly_division {k : ℕ} (hk : 1 ≤ k) (Q : ℚ[X])
    (hdeg : Q.natDegree ≤ k) (h0 : Q.coeff 0 = 0) :
    ∃ (c : ℚ) (R : ℚ[X]),
      Q = Polynomial.C c * okounkovPoly (k + 1) + (Polynomial.X - Polynomial.C 1) * R ∧
        R.natDegree < k ∧ R.coeff 0 = 0 := by
  obtain ⟨hpdeg, hp0, hp1⟩ := okounkovPoly_spec (show 2 ≤ k + 1 by omega)
  let c := Q.eval 1 / (okounkovPoly (k + 1)).eval 1
  have hdiv : Polynomial.X - Polynomial.C 1 ∣ Q - Polynomial.C c * okounkovPoly (k + 1) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, c, div_mul_cancel₀ _ hp1]
  obtain ⟨R, hR⟩ := hdiv
  refine ⟨c, R, ?_, ?_, ?_⟩
  · rw [← hR]
    ring
  · by_cases hr : R = 0
    · simp [hr]
      omega
    have hbound := natDegree_sub_le_of_le hdeg
      ((natDegree_C_mul_le c _).trans (Nat.le_of_lt_succ hpdeg))
    rw [hR, natDegree_mul (X_sub_C_ne_zero _) hr, natDegree_X_sub_C] at hbound
    omega
  · have he := congrArg (Polynomial.eval 0) hR
    rw [coeff_zero_eq_eval_zero] at h0 hp0 ⊢
    simpa [h0, hp0, sub_eq_zero, eq_comm] using he

private theorem okounkov_weight_split (k m : ℕ) (hm : 0 < m) (c : ℚ)
    (Q R : Polynomial ℚ)
    (hQ : Q = Polynomial.C c * okounkovPoly (k + 1) + (Polynomial.X - Polynomial.C 1) * R) :
    Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ (k + 1) =
      c • (Polynomial.aeval (X ^ m : ℚ⟦X⟧) (okounkovPoly (k + 1)) * ((1 - X ^ m)⁻¹) ^ (k + 1)) -
        Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k := by
  have hInv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm.ne'])
  have hc : (X ^ m - 1 : ℚ⟦X⟧) * (1 - X ^ m)⁻¹ = -1 := by
    rw [← neg_sub, neg_mul, hInv]
  rw [hQ, map_add, map_mul, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_C,
    Polynomial.aeval_X, map_one, add_mul, Algebra.smul_def]
  linear_combination (Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k) * hc

-- Keep all cutoffs together: the coefficients of the linear combination cannot depend on them.
private noncomputable def okounkovPartialSpan : Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ w : List ℕ, (∀ k ∈ w, 2 ≤ k) ∧
    f = qMZVPartial (w.map fun k => (k, okounkovPoly k))}

private noncomputable def qMZVPrefix (k : ℕ) (Q : Polynomial ℚ) :
    (ℕ → ℚ⟦X⟧) →ₗ[ℚ] (ℕ → ℚ⟦X⟧) where
  toFun f M := ∑ m ∈ Finset.Ioo 0 M,
    Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ k * f m
  map_add' f g := by ext M; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext M; simp [Finset.smul_sum]

private theorem qMZVPrefix_partial (k : ℕ) (Q : Polynomial ℚ) (w : List (ℕ × Polynomial ℚ)) :
    qMZVPrefix k Q (qMZVPartial w) = qMZVPartial ((k, Q) :: w) :=
  funext fun M => (qMZVPartial_cons k Q w M).symm

private theorem okounkovPrefix_mem {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℚ⟦X⟧}
    (hf : f ∈ okounkovPartialSpan) : qMZVPrefix k (okounkovPoly k) f ∈ okounkovPartialSpan := by
  have h : okounkovPartialSpan ≤ okounkovPartialSpan.comap (qMZVPrefix k (okounkovPoly k)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change qMZVPrefix k (okounkovPoly k) (qMZVPartial _) ∈ okounkovPartialSpan
    rw [qMZVPrefix_partial]
    apply Submodule.subset_span
    exact ⟨k :: w, List.forall_mem_cons.mpr ⟨hk, hw⟩, rfl⟩
  exact h hf

private theorem qMZVPrefix_mem {f : ℕ → ℚ⟦X⟧} (hf : f ∈ okounkovPartialSpan)
    (k : ℕ) (hk : 0 < k) (Q : Polynomial ℚ) (hdeg : Q.natDegree < k) (h0 : Q.coeff 0 = 0) :
    qMZVPrefix k Q f ∈ okounkovPartialSpan := by
  induction k generalizing Q with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · have he : Q = 0 := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (by omega : Q.natDegree ≤ 0), h0, map_zero]
      subst Q
      have : qMZVPrefix (k + 1) 0 f = 0 := by ext M; simp [qMZVPrefix]
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨c, R, hQ, hR, hR0⟩ := okounkovPoly_division (by omega) Q (Nat.le_of_lt_succ hdeg) h0
    have he : qMZVPrefix (k + 1) Q f =
        c • qMZVPrefix (k + 1) (okounkovPoly (k + 1)) f - qMZVPrefix k R f := by
      funext M
      simp only [qMZVPrefix, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rw [okounkov_weight_split k m (Finset.mem_Ioo.mp hm).1 c Q R hQ, sub_mul, smul_mul_assoc]
    rw [he]
    exact okounkovPartialSpan.sub_mem
      (okounkovPartialSpan.smul_mem c (okounkovPrefix_mem (by omega) hf))
      (ih (by omega) R hR hR0)

private theorem qMZVPartial_mem_okounkovPartialSpan (w : List (ℕ × Polynomial ℚ))
    (hw : ∀ p ∈ w, 0 < p.1 ∧ p.2.natDegree < p.1 ∧ p.2.coeff 0 = 0) :
    qMZVPartial w ∈ okounkovPartialSpan := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | cons p w ih =>
    have hp := hw p (List.mem_cons_self ..)
    have ht := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    obtain ⟨k, Q⟩ := p
    rw [← qMZVPrefix_partial]
    exact qMZVPrefix_mem ht k hp.1 Q hp.2.1 hp.2.2

private noncomputable def qMZVDiagonal : (ℕ → ℚ⟦X⟧) →ₗ[ℚ] ℚ⟦X⟧ where
  toFun f := PowerSeries.mk fun N => coeff N (f (N + 1))
  map_add' f g := by ext N; simp
  map_smul' c f := by ext N; simp

private theorem qMZVDiagonal_partial (w : List (ℕ × Polynomial ℚ))
    (h0 : ∀ p ∈ w.head?, p.2.coeff 0 = 0) : qMZVDiagonal (qMZVPartial w) = qMZV w := by
  ext N
  simpa [qMZVDiagonal] using (coeff_qMZV_eq_coeff_partial w h0 (Nat.lt_succ_self N)).symm

private theorem okounkovWord_spec (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) :
    ∀ p ∈ w.map (fun k => (k, okounkovPoly k)),
      0 < p.1 ∧ p.2.natDegree < p.1 ∧ p.2.coeff 0 = 0 := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hdeg, h0, _⟩ := okounkovPoly_spec (hw k hk)
  exact ⟨by have := hw k hk; omega, hdeg, h0⟩

/-- **Coefficient stabilization for Okounkov qMZVs.** If every index of a word is at
least two and $N < M$, the coefficient of $q^N$ equals the same coefficient of the
general qMZV partial sum with the Okounkov numerators and cutoff $m_1 < M$. -/
public theorem coeff_okounkovQMZV_eq_coeff_partial (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k)
    {N M : ℕ} (hNM : N < M) :
    coeff N (okounkovQMZV w) =
      coeff N (qMZVPartial (w.map fun k => (k, okounkovPoly k)) M) := by
  unfold okounkovQMZV
  exact coeff_qMZV_eq_coeff_partial _
    (fun p hp => (okounkovWord_spec w hw p (List.mem_of_mem_head? hp)).2.2) hNM

/-- **Okounkov qMZVs span $\mathcal{Z}^\circ_{q,1}$.** The space $\mathcal{Z}^\circ_{q,1}$ equals
the $\mathbb{Q}$-linear span of the Okounkov qMZVs $\zeta_q^{\mathrm{Oko}}(k_1, \dots, k_r)$ over
all indices of length $r \ge 0$ with every $k_i \ge 2$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 13 (after Bachmann–Kühn) (`integers-2024-A6-prop-13`). -/
public theorem qMZVSpaceCirc_one_eq_span_okounkovQMZV :
    qMZVSpaceCirc 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = okounkovQMZV k} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have h0 : ∀ p ∈ w.head?, p.2.coeff 0 = 0 :=
      fun p hp => (hw p (List.mem_of_mem_head? hp)).2.2
    rw [← qMZVDiagonal_partial w h0]
    have hm : qMZVDiagonal (qMZVPartial w) ∈ okounkovPartialSpan.map qMZVDiagonal :=
      Submodule.mem_map_of_mem (qMZVPartial_mem_okounkovPartialSpan w hw)
    refine (show okounkovPartialSpan.map qMZVDiagonal ≤ _ from ?_) hm
    rw [okounkovPartialSpan, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    ext N
    rw [coeff_okounkovQMZV_eq_coeff_partial v hv (Nat.lt_succ_self N)]
    simp [qMZVDiagonal]
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact qMZV_mem_qMZVSpaceCirc 1 _ (okounkovWord_spec w hw)

end

end MetaMathlibExt
