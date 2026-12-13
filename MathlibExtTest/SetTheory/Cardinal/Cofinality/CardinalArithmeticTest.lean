/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.SetTheory.Cardinal.Regular
import MathlibExt.SetTheory.Cardinal.Cofinality.CardinalArithmetic

/-! # Clients of the cardinal power estimates and the Silver step -/

open Cardinal Ordinal

universe u

private theorem aleph_one_lt_beth_omega : ℵ₁ < ℶ_ (ω : Ordinal.{u}) := by
  exact (aleph_lt_aleph.2 (by simp)).trans_le (aleph_le_beth _)

private theorem beth_omega_cof : (ℶ_ (ω : Ordinal.{u})).ord.cof = ℵ₀ := by
  simpa only [Function.comp_apply] using
    (cof_map_of_isNormal (Cardinal.isNormal_ord.comp Cardinal.isNormal_beth)
      isSuccLimit_omega0).trans cof_omega0

private theorem power_le_of_bases_below_beth_omega {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hτlt : τ < ℶ_ (ω : Ordinal.{u})) :
    ∀ μ < ℶ_ (ω : Ordinal.{u}), μ ^ τ ≤ ℶ_ (ω : Ordinal.{u}) := by
  intro μ hμ
  have hlim := isStrongLimit_beth.2 isSuccLimit_omega0.isSuccPrelimit
  have hinf := hτ.trans (le_max_right μ τ)
  calc
    μ ^ τ ≤ max μ τ ^ max μ τ :=
      (power_le_power_right (le_max_left μ τ)).trans
        (power_le_power_left (aleph0_pos.trans_le hinf).ne' (le_max_right μ τ))
    _ = 2 ^ max μ τ := power_self_eq hinf
    _ ≤ ℶ_ (ω : Ordinal.{u}) := (hlim.isStrongPrelimit (max_lt hμ hτlt)).le

/-- At `ℶ_ω`, the cofinality bound compares an uncountable exponent with a countable one. -/
private theorem beth_omega_power_aleph_one :
    (ℶ_ (ω : Ordinal.{u})) ^ ℵ₁ ≤ (ℶ_ (ω : Ordinal.{u})) ^ ℵ₀ := by
  rw [← beth_omega_cof]
  exact power_le_power_cof_ord_of_forall_lt (aleph0_le_beth _)
    (power_le_of_bases_below_beth_omega aleph0_lt_aleph_one.le aleph_one_lt_beth_omega)

/-- The continuum has uncountable cofinality and is fixed by countable exponentiation. -/
private theorem continuum_power_aleph0 :
    ((2 : Cardinal.{u}) ^ ℵ₀) ^ ℵ₀ = (2 : Cardinal.{u}) ^ ℵ₀ := by
  apply power_aleph0_eq_of_lt_cof_ord (cantor ℵ₀).le (lt_cof_ord_power le_rfl one_lt_two)
  intro μ hμ
  exact (power_le_power_right hμ.le).trans_eq (by rw [← power_mul, mul_eq_self le_rfl])

/-- At countable cofinality, the smaller-base bounds at `ℶ_ω` can hold while the power
strictly exceeds the base. -/
private theorem beth_omega_countable_power_boundary :
    (∀ μ < ℶ_ (ω : Ordinal.{u}), μ ^ ℵ₀ ≤ ℶ_ (ω : Ordinal.{u})) ∧
      ℶ_ (ω : Ordinal.{u}) < (ℶ_ (ω : Ordinal.{u})) ^ ℵ₀ := by
  refine ⟨power_le_of_bases_below_beth_omega le_rfl
    (aleph0_lt_aleph_one.trans aleph_one_lt_beth_omega), ?_⟩
  rw [← beth_omega_cof]
  exact lt_power_cof_ord (aleph0_le_beth _)

private theorem sch_below_aleph_one (μ : Cardinal.{u}) (hμ : μ < ℵ₁) (hμinf : ℵ₀ ≤ μ)
    (hcf : μ.ord.cof < μ) : False := by
  have heq := hμinf.antisymm (Order.le_of_lt_succ (hμ.trans_eq succ_aleph0.symm))
  subst μ
  exact hcf.not_ge isRegular_aleph0.le_cof_ord

/-- Below `ℵ₁` all infinite cardinals are regular, so the local SCH premise is available
and the power bound applies at `ℵ₀` with exponent `ℵ₁`. -/
private theorem aleph0_power_aleph_one_bound :
    (ℵ₀ : Cardinal.{u}) ^ ℵ₁ ≤ max (2 ^ ℵ₁) (Order.succ ℵ₀) := by
  exact power_le_max_two_power_succ_of_sch_below aleph0_lt_aleph_one.le
    (Λ := ℵ₁) (fun μ hμ hμinf hcf _ => (sch_below_aleph_one μ hμ hμinf hcf).elim)
    ℵ₀ aleph0_lt_aleph_one

/-- At the first uncountable cardinal, the Silver step applies unconditionally. -/
private theorem aleph_one_silver_formula :
    (ℵ₁ : Cardinal.{u}) ^ ℵ₁ = Order.succ ℵ₁ + (2 : Cardinal.{u}) ^ ℵ₁ := by
  have hc := (isRegular_aleph_one : Cardinal.IsRegular (ℵ₁ : Cardinal.{u})).cof_ord
  simpa only [hc] using power_cof_ord_eq_succ_add_of_sch_below (κ := (ℵ₁ : Cardinal.{u}))
    aleph0_lt_aleph_one.le (by rw [hc]; exact aleph0_lt_aleph_one)
    (fun μ hμ hμinf hcf _ => (sch_below_aleph_one μ hμ hμinf hcf).elim)

/-- At a singular strong limit of uncountable cofinality, local SCH yields the successor
formula. Strong limit supplies the strict powerset bound at the cofinality. -/
private theorem silver_at_singular_strong_limit {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hlim : κ.IsStrongLimit) (hcf : ℵ₀ < κ.ord.cof)
    (hbelow : ∀ μ < κ, ℵ₀ ≤ μ → μ.ord.cof < μ →
      (2 : Cardinal.{u}) ^ μ.ord.cof < μ → μ ^ μ.ord.cof = Order.succ μ) :
    κ ^ κ.ord.cof = Order.succ κ := by
  have hbase := hlim.isStrongPrelimit hκ.cof_ord_lt
  rw [power_cof_ord_eq_succ_add_of_sch_below hκ.aleph0_le hcf hbelow,
    add_eq_max (hκ.aleph0_le.trans (Order.le_succ κ)),
    max_eq_left (hbase.le.trans (Order.le_succ κ))]

/-- The nonzero limit points below `ω₁` form a club. -/
private theorem club_limits_below_omega_one :
    IsClub {a : (ℵ₁ : Cardinal.{u}).ord.ToType | Order.IsSuccLimit a} := by
  apply Order.isClub_setOf_isSuccLimit
  rw [cof_toType, isRegular_aleph_one.cof_ord]
  exact aleph0_lt_aleph_one

/-- The countable order `ℕ` fails the club conclusion for nonzero limit points. -/
private theorem nat_limits_not_club : ¬ IsClub {n : ℕ | Order.IsSuccLimit n} := by
  intro h
  obtain ⟨n, hn, hpos⟩ := h.isCofinal 1
  change Order.IsSuccLimit n at hn
  obtain ⟨m, hm, hmn⟩ := hn.lt_iff_nonempty_Ioo.mp (show n - 1 < n by omega)
  omega
