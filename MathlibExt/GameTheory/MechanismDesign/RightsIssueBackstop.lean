/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Nontransferable rights and an underwritten equity issue -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RightsIssueBackstop
open Finset

/-- **Net wealth after subscribing for new shares.** With $n>0$ old units worth $V$ in
total, an issue raises $C>0$ at positive price $k$. Every dollar injected adds a dollar
to the company and buys $1/k$ new units. An old investor with ownership fraction $s$
subscribing $t$ dollars has $(sn+t/k)$ units after the transaction; deduct its new cash
outlay to measure wealth on the old basis. Unsubscribed rights cannot be sold and the
standby investor purchases every leftover unit at the same price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes share
ownership. The fixed-raise subscription and net wealth accounting are defined here. -/
def wealth (n V C k s t : ℝ) := (s * n + t / k) * ((V + C) / (n + C / k)) - t

/-- **Feasible discount window and underwriting compensation.** Let $n,V,C>0$. Nonnegative fractions
$s_i$ sum to one. Old investors use $t_i=\min(s_iC,h_i)$ of their rights with cash
limits $h_i≥0$. Write $d_i=s_iC-t_i$, $D=\sum d_i>0$. At price $0<k≤V/n$ each old
owner loses $d_i r$ and the standby investor gains exactly $Dr$, where
$r=(V-nk)/(C+nk)$. All attainable bonuses per standby dollar are $0≤r<V/C$, with unique
price $(V-Cr)/(n(1+r))$. Consequently loss limits $l_i≥0$ and a required standby gain
$G≥0$ are feasible exactly when $G/D<V/C$ and $d_i G≤Dl_i$ for every owner. The largest
acceptable price when feasible is the one paying exactly $G$; full price works exactly at $G=0$.
A zero price is excluded, not treated as a way of issuing infinitely many shares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns shareholders.
The capped issue, price range and exact compensation test are proved here. -/
theorem issue {I : Type*} [Fintype I] (s h l : I → ℝ) (n V C G : ℝ) (units : 0 < n)
    (worth : 0 < V) (raise : 0 < C) (gain : 0 ≤ G) (shares : ∀ i, 0 ≤ s i)
    (sum : ∑ i, s i = 1) (cash : ∀ i, 0 ≤ h i) (caps : ∀ i, 0 ≤ l i) :
    let t := fun i => min (s i * C) (h i); let d := fun i => s i * C - t i; let D := ∑ i, d i
    let r := fun k : ℝ => (V - n * k) / (C + n * k)
    let price := fun z : ℝ => (V - C * z) / (n * (1 + z))
    let good := fun k : ℝ => k ∈ Set.Ioc 0 (V / n) ∧ G ≤ wealth n V C k 0 D ∧
      ∀ i, s i * V - wealth n V C k (s i) (t i) ≤ l i
    0 < D → D=C-∑ i, t i ∧ (∀ i, 0 ≤ t i ∧ 0 ≤ d i) ∧
      (∀ k ∈ Set.Ioc (0 : ℝ) (V / n), r k ∈ Set.Ico 0 (V / C) ∧ price (r k)=k ∧
        wealth n V C k 0 D=D * r k ∧ ∀ i, s i * V - wealth n V C k (s i) (t i)=d i * r k) ∧
      (∀ z ∈ Set.Ico (0 : ℝ) (V / C), price z ∈ Set.Ioc 0 (V / n) ∧ r (price z)=z) ∧
      ((∃ k, good k) ↔ G / D < V / C ∧ ∀ i, d i * G ≤ D * l i) ∧
      ((∃ k, good k) → IsGreatest {k | good k} (price (G / D))) ∧ (good (V / n) ↔ G=0) := by
  intro t d D r price good pd
  have nd i : 0 ≤ d i := sub_nonneg.mpr (min_le_left ..)
  have value k (ok : k ∈ Set.Ioc (0 : ℝ) (V / n)) :
      r k ∈ Set.Ico 0 (V / C) ∧ price (r k)=k ∧ wealth n V C k 0 D=D * r k ∧
        ∀ i, s i * V - wealth n V C k (s i) (t i)=d i * r k := by
    have nk := mul_pos units ok.1; have den := add_pos raise nk
    have nn : 0 ≤ V - n * k := by linarith only [(le_div_iff₀ units).1 ok.2]
    have cl : r k * (C + n * k)=V - n * k := div_mul_cancel₀ _ den.ne'
    have nr : 0 ≤ r k := div_nonneg nn den.le
    have newden := add_pos units (div_pos raise ok.1)
    refine ⟨⟨nr, (div_lt_div_iff₀ den raise).2 (by
      nlinarith only [mul_pos nk (add_pos worth raise)])⟩,
      (div_eq_iff (mul_pos units (by linarith : 0 < 1 + r k)).ne').2 (by linarith only [cl]),
      ?_, ?_⟩
    · dsimp [wealth, r]; field_simp [ok.1.ne', newden.ne', den.ne']; ring
    · intro i; dsimp [wealth, r, d]; field_simp [ok.1.ne', newden.ne', den.ne']; ring
  have inverse z (hz : z ∈ Set.Ico (0 : ℝ) (V / C)) :
      price z ∈ Set.Ioc 0 (V / n) ∧ r (price z)=z := by
    have p := mul_pos units (show 0 < 1 + z by linarith [hz.1])
    have npos : 0 < price z := div_pos (by nlinarith only [(lt_div_iff₀ raise).1 hz.2]) p
    have id : price z * (n * (1 + z))=V - C * z := div_mul_cancel₀ _ p.ne'
    have den := add_pos raise (mul_pos units npos)
    refine ⟨⟨npos, (le_div_iff₀ units).2 ?_⟩, (div_eq_iff den.ne').2 (by linarith only [id])⟩
    nlinarith only [id, mul_nonneg hz.1 (add_pos raise (mul_pos units npos)).le]
  let z := G / D; have nz : 0 ≤ z := div_nonneg gain pd.le
  have enough k (ok : good k) : z ≤ r k ∧ ∀ i, d i * r k ≤ l i := by
    have v := value k ok.1; refine ⟨(div_le_iff₀ pd).2 (by linarith only [v.2.2.1, ok.2.1]), ?_⟩
    intro i; linarith only [v.2.2.2 i, ok.2.2 i]
  have realize (small : z < V / C) (all : ∀ i, d i * G ≤ D * l i) : good (price z) := by
    obtain ⟨ad, eq⟩ := inverse z ⟨nz, small⟩; obtain ⟨_, _, cash, own⟩ := value _ ad
    rw [eq] at cash own; have debt : z * D=G := div_mul_cancel₀ _ pd.ne'
    refine ⟨ad, by linarith only [cash, debt], ?_⟩; intro i; rw [own]
    apply (mul_le_mul_iff_left₀ pd).1
    nlinarith only [all i, show d i * (z * D - G)=0 by rw [debt]; ring]
  have feas : (∃ k, good k) ↔ z < V / C ∧ ∀ i, d i * G ≤ D * l i := by
    refine ⟨?_, fun ⟨hs, ha⟩ => ⟨_, realize hs ha⟩⟩; rintro ⟨k, ok⟩
    obtain ⟨b, up⟩ := enough k ok; refine ⟨b.trans_lt (value _ ok.1).1.2, ?_⟩; intro i
    have e := (mul_le_mul_of_nonneg_left b (nd i)).trans (up i)
    have eq : z * D=G := div_mul_cancel₀ _ pd.ne'; rw [← eq]
    nlinarith only [mul_le_mul_of_nonneg_right e pd.le]
  refine ⟨?_, fun i => ⟨le_min (mul_nonneg (shares i) raise.le) (cash i), nd i⟩,
    value, inverse, feas, ?_, ?_⟩
  · dsimp [D, d]; rw [sum_sub_distrib,← sum_mul, sum, one_mul]
  · intro existsK; obtain ⟨hs, ha⟩ := feas.1 existsK; refine ⟨realize hs ha, ?_⟩; intro k ok
    have b := (enough k ok).1
    have nk := (ok.1 : k ∈ Set.Ioc (0 : ℝ) (V / n)).1
    have eq := div_mul_cancel₀ (V - n * k) (add_pos raise (mul_pos units nk)).ne'
    change r k * (C + n * k)=V - n * k at eq
    apply (le_div_iff₀ (mul_pos units (by linarith : 0 < 1 + z))).2
    nlinarith only [eq, mul_nonneg (sub_nonneg.mpr b) (add_pos raise (mul_pos units nk)).le]
  · have z0 : price 0=V / n := by simp [price]
    have re := inverse 0 ⟨le_rfl, div_pos worth raise⟩; rw [z0] at re
    have v := value (V / n) re.1; constructor
    · intro ok; have x := ok.2.1; rw [v.2.2.1, re.2, mul_zero] at x
      exact le_antisymm x gain
    · intro eq; refine ⟨re.1, ?_, ?_⟩
      · rw [eq, v.2.2.1, re.2, mul_zero]
      · intro i; rw [v.2.2.2 i, re.2, mul_zero]; exact caps i

end MathlibExt.GameTheory.RightsIssueBackstop
