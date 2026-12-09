/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bishop–Cannings theorem, Haigh's condition, and regular ESSs

For a finite symmetric matrix game with payoff matrix `A : Matrix ι ι ℝ` and mixed strategies `p`
in the simplex (`IsMixed p`), the expected payoff of `q` against `p` is `q ⬝ᵥ (A *ᵥ p)`, and `p`
is an evolutionarily stable strategy (`IsESS A p`) if for every mixed `q ≠ p` either
`q ⬝ᵥ (A *ᵥ p) < p ⬝ᵥ (A *ᵥ p)`, or `q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p)` and
`q ⬝ᵥ (A *ᵥ q) < p ⬝ᵥ (A *ᵥ q)`.

## Main results

* `not_isESS_of_support_subset` (**Bishop–Cannings support theorem**, Bishop & Cannings 1976,
  1978): if `p` is an ESS and `q ≠ p` is a mixed strategy whose support is contained in the
  support of `p`, then `q` is not an ESS.
* `haigh_condition` (**Haigh's necessary condition**, Haigh 1975; Taylor & Jonker 1978): if `p` is
  an ESS, then `x ⬝ᵥ (A *ᵥ x) < 0` for every nonzero `x` with `∑ i, x i = 0` whose support is
  contained in the support of `p`.
* `isESS_of_regular` (**Regular ESS sufficiency**, Taylor & Jonker 1978): a mixed strategy `p`
  whose support strategies earn `p ⬝ᵥ (A *ᵥ p)`, whose off-support strategies earn strictly less,
  and which satisfies Haigh's negative-definiteness condition on its support tangent space is an
  ESS.

## References

* D. T. Bishop and C. Cannings, *Models of animal conflict*, Adv. Appl. Probab. **8** (1976),
  616–621.
* D. T. Bishop and C. Cannings, *A generalized war of attrition*, J. Theor. Biol. **70** (1978),
  85–124. https://doi.org/10.1016/0022-5193(78)90304-1
* J. Haigh, *Game theory and evolution*, Adv. Appl. Probab. **7** (1975), 8–11.
* P. D. Taylor and L. B. Jonker, *Evolutionarily stable strategies and game dynamics*,
  Math. Biosci. **40** (1978), 145–156.
-/

@[expose] public section

namespace Domains.Biology.Ecology.BishopCannings

open Matrix
open MathlibExt.Biology.Dynamics.Replicator (IsESS IsNash)
open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

/-- At any symmetric Nash equilibrium `p`, every pure strategy `i` in the support of `p` earns the
equilibrium payoff `p ⬝ᵥ (A *ᵥ p)`. -/
private lemma mulVec_eq_of_isNash_of_pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (h : IsNash A p) {i : ι} (hi : 0 < p i) : (A *ᵥ p) i = p ⬝ᵥ (A *ᵥ p) := by
  classical
  have hle : ∀ j, (A *ᵥ p) j ≤ p ⬝ᵥ (A *ᵥ p) := fun j => by
    have hj : (∀ k, 0 ≤ (Pi.single j 1 : ι → ℝ) k) ∧ ∑ k, (Pi.single j 1 : ι → ℝ) k = 1 :=
      ⟨fun k => by by_cases hkj : k = j <;> simp [hkj], by simp⟩
    simpa [single_dotProduct] using h.2 _ hj
  have hsum : ∑ j, p j * ((A *ᵥ p) j - p ⬝ᵥ (A *ᵥ p)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.1.2, one_mul]
    exact sub_self _
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (h.1.1 j) (sub_nonpos.2 (hle j))).1 hsum i (Finset.mem_univ i)
  rcases mul_eq_zero.1 h0 with hp0 | hsub0
  · exact absurd hp0 hi.ne'
  · exact sub_eq_zero.1 hsub0

/-- If every pure strategy `i` in the support of `v` (`v i ≠ 0`) earns the same payoff
`(A *ᵥ p) i = c` against `p`, then `v ⬝ᵥ (A *ᵥ p) = (∑ i, v i) * c`. -/
private lemma dotProduct_mulVec_eq_of_mulVec_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {p v : ι → ℝ} {c : ℝ} (hc : ∀ i, v i ≠ 0 → (A *ᵥ p) i = c) :
    v ⬝ᵥ (A *ᵥ p) = (∑ i, v i) * c := by
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hvi : v i = 0
  · simp [hvi]
  · rw [hc i hvi]

/-- Any vector `v` supported inside the support of a symmetric Nash equilibrium `p` satisfies
`v ⬝ᵥ (A *ᵥ p) = (∑ i, v i) * (p ⬝ᵥ (A *ᵥ p))`. -/
private lemma dotProduct_mulVec_eq_of_supp {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {p v : ι → ℝ} (h : IsNash A p) (hsupp : ∀ i, v i ≠ 0 → 0 < p i) :
    v ⬝ᵥ (A *ᵥ p) = (∑ i, v i) * (p ⬝ᵥ (A *ᵥ p)) :=
  dotProduct_mulVec_eq_of_mulVec_eq fun i hi => mulVec_eq_of_isNash_of_pos h (hsupp i hi)

/-- **No nested ESS supports** (Bishop & Cannings 1976; Bishop & Cannings 1978, Theorem 3): for a
real square payoff matrix `A : Matrix ι ι ℝ` on a finite type `ι` and an ESS `p` (`IsESS A p`), if
`q` is a mixed strategy (`IsMixed q`) with `q ≠ p` whose support is contained in the support of `p`
(`∀ i, 0 < q i → 0 < p i`), then `q` is not an ESS (`¬ IsESS A q`).

Sources: Bishop and Cannings (1976); Bishop and Cannings (1978), Theorem 3. -/
public theorem not_isESS_of_support_subset {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (p q : ι → ℝ) (hp : IsESS A p) (hq : IsMixed q) (hne : q ≠ p)
    (hsupp : ∀ i, 0 < q i → 0 < p i) :
    ¬ IsESS A q := by
  intro hqESS
  have hsupp' : ∀ i, q i ≠ 0 → 0 < p i := fun i hqi =>
    hsupp i (lt_of_le_of_ne (hq.1 i) hqi.symm)
  have hqp : q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p) := by
    rw [dotProduct_mulVec_eq_of_supp hp.isNash hsupp', hq.2, one_mul]
  have hlt : q ⬝ᵥ (A *ᵥ q) < p ⬝ᵥ (A *ᵥ q) := by
    rcases hp.2 q hq hne with h1 | h1
    · exact absurd hqp h1.ne
    · exact h1.2
  have hle : p ⬝ᵥ (A *ᵥ q) ≤ q ⬝ᵥ (A *ᵥ q) := hqESS.isNash.2 p hp.1
  linarith

/-- **Haigh's condition** (Haigh 1975; Taylor & Jonker 1978): for a real square payoff matrix
`A : Matrix ι ι ℝ` on a finite type `ι` and an ESS `p` (`IsESS A p`), every nonzero vector
`x : ι → ℝ` (`x ≠ 0`) with zero coordinate sum (`∑ i, x i = 0`) whose support is contained in the
support of `p` (`∀ i, x i ≠ 0 → 0 < p i`) satisfies `x ⬝ᵥ (A *ᵥ x) < 0`.

Sources: Haigh (1975); Taylor and Jonker (1978). -/
public theorem haigh_condition {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (p : ι → ℝ)
    (hp : IsESS A p) (x : ι → ℝ) (hx : x ≠ 0) (hsum : ∑ i, x i = 0)
    (hsupp : ∀ i, x i ≠ 0 → 0 < p i) :
    x ⬝ᵥ (A *ᵥ x) < 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  let S : Finset ι := Finset.univ.filter fun i => x i ≠ 0
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let m : ℝ := S.inf' hS p
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hS).mpr fun i hi => hsupp i (Finset.mem_filter.mp hi).2
  let M : ℝ := ∑ i, |x i|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have h1M : 0 < 1 + M := by linarith
  let ε : ℝ := m / (1 + M)
  have hε : 0 < ε := div_pos hm_pos h1M
  let q : ι → ℝ := p + ε • x
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i => by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxi : x i = 0
    · simpa [hxi] using hp.1.1 i
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
      have hmi : m ≤ p i := Finset.inf'_le p hiS
      have hxi_le_M : |x i| ≤ M :=
        Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
      have hneg_le : -x i ≤ 1 + M := by linarith [neg_le_abs (x i)]
      have hε_le : ε * (-x i) ≤ m := by
        calc ε * (-x i) ≤ ε * (1 + M) := mul_le_mul_of_nonneg_left hneg_le hε.le
          _ = m := div_mul_cancel₀ m h1M.ne'
      linarith
  have hq_sum : ∑ i, q i = 1 := by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.1.2, hsum, mul_zero, add_zero]
  have hq_ne : q ≠ p := by
    intro hqp
    have h0 : ε * x i₀ = 0 := by
      have hfun := congr_fun hqp i₀
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfun
      linarith
    exact mul_ne_zero hε.ne' hi₀ h0
  have hxp : x ⬝ᵥ (A *ᵥ p) = 0 := by
    rw [dotProduct_mulVec_eq_of_supp hp.isNash hsupp, hsum, zero_mul]
  have hqp : q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p) := by
    simp only [q, add_dotProduct, smul_dotProduct, smul_eq_mul, hxp, mul_zero, add_zero]
  have hlt : q ⬝ᵥ (A *ᵥ q) < p ⬝ᵥ (A *ᵥ q) := by
    rcases hp.2 q ⟨hq_nonneg, hq_sum⟩ hq_ne with h1 | h1
    · exact absurd hqp h1.ne
    · exact h1.2
  have hdiff : q ⬝ᵥ (A *ᵥ q) - p ⬝ᵥ (A *ᵥ q) = ε ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
    simp only [q, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hxp]
    ring
  have hε2_neg : ε ^ 2 * (x ⬝ᵥ (A *ᵥ x)) < 0 := by linarith
  by_contra hnonneg
  exact not_lt.mpr (mul_nonneg (sq_nonneg ε) (not_lt.mp hnonneg)) hε2_neg

/-- **Regular ESS** (Taylor & Jonker 1978): for a real square payoff matrix `A : Matrix ι ι ℝ` on
a finite type `ι`, if `p : ι → ℝ` is a mixed strategy (`IsMixed p`) such that (1) every pure
strategy in the support earns `(A *ᵥ p) i = p ⬝ᵥ (A *ᵥ p)`, (2) every pure strategy outside the
support earns `(A *ᵥ p) j < p ⬝ᵥ (A *ᵥ p)`, and (3) `x ⬝ᵥ (A *ᵥ x) < 0` for every nonzero `x`
with `∑ i, x i = 0` and support contained in the support of `p`, then `p` is an ESS (`IsESS A p`).

Source: Taylor and Jonker (1978). -/
public theorem isESS_of_regular {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (p : ι → ℝ)
    (hp : IsMixed p) (heq : ∀ i, 0 < p i → (A *ᵥ p) i = p ⬝ᵥ (A *ᵥ p))
    (hlt : ∀ j, p j = 0 → (A *ᵥ p) j < p ⬝ᵥ (A *ᵥ p))
    (hneg : ∀ x : ι → ℝ, x ≠ 0 → ∑ i, x i = 0 → (∀ i, x i ≠ 0 → 0 < p i) →
      x ⬝ᵥ (A *ᵥ x) < 0) :
    IsESS A p := by
  refine ⟨hp, fun q hq hne => ?_⟩
  have hle_all : ∀ i, (A *ᵥ p) i ≤ p ⬝ᵥ (A *ᵥ p) := fun i => by
    rcases (hp.1 i).eq_or_lt with h0 | hpos
    · exact (hlt i h0.symm).le
    · exact (heq i hpos).le
  by_cases hout : ∃ j, p j = 0 ∧ 0 < q j
  · obtain ⟨j, hpj, hqj⟩ := hout
    left
    have hsum_lt : ∑ i, q i * (A *ᵥ p) i < ∑ i, q i * (p ⬝ᵥ (A *ᵥ p)) := by
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle_all i) (hq.1 i)) ?_
      exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hlt j hpj) hqj⟩
    simpa only [dotProduct, ← Finset.sum_mul, hq.2, one_mul] using hsum_lt
  · have hq_zero_of_p_zero : ∀ i, p i = 0 → q i = 0 := fun i hpi => by
      have hnot : ¬ 0 < q i := fun hqi => hout ⟨i, hpi, hqi⟩
      exact le_antisymm (not_lt.mp hnot) (hq.1 i)
    have hq_supp : ∀ i, q i ≠ 0 → 0 < p i := fun i hqi => by
      rcases (hp.1 i).eq_or_lt with h0 | hpos
      · exact absurd (hq_zero_of_p_zero i h0.symm) hqi
      · exact hpos
    have hqp : q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p) := by
      rw [dotProduct_mulVec_eq_of_mulVec_eq fun i hi => heq i (hq_supp i hi), hq.2, one_mul]
    let x : ι → ℝ := q - p
    have hx_ne : x ≠ 0 := sub_ne_zero.mpr hne
    have hx_sum : ∑ i, x i = 0 := by
      simp only [x, Pi.sub_apply, Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
    have hx_supp : ∀ i, x i ≠ 0 → 0 < p i := fun i hxi => by
      rcases (hp.1 i).eq_or_lt with h0 | hpos
      · have hqi0 : q i = 0 := hq_zero_of_p_zero i h0.symm
        exact absurd (by simp [x, h0.symm, hqi0]) hxi
      · exact hpos
    have hxAx : x ⬝ᵥ (A *ᵥ x) < 0 := hneg x hx_ne hx_sum hx_supp
    have hxp : x ⬝ᵥ (A *ᵥ p) = 0 := by
      simp only [x, sub_dotProduct, hqp, sub_self]
    have hdiff : q ⬝ᵥ (A *ᵥ q) - p ⬝ᵥ (A *ᵥ q) = x ⬝ᵥ (A *ᵥ x) := by
      have hq_eq : q = x + p := by simp [x]
      have hsub : q ⬝ᵥ (A *ᵥ q) - p ⬝ᵥ (A *ᵥ q) = x ⬝ᵥ (A *ᵥ q) := by
        simp only [x, sub_dotProduct]
      rw [hsub, hq_eq, mulVec_add, dotProduct_add, hxp, add_zero]
    exact Or.inr ⟨hqp, by linarith⟩

end Domains.Biology.Ecology.BishopCannings
