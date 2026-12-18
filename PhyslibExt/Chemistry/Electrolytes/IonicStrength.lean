/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.SolutionComposition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Ionic strength

The ionic strength `I = (1/2) ∑ᵢ bᵢ zᵢ²` of an electrolyte solution, on the molality basis and on
the concentration basis, with the vanishing contribution of uncharged species, the ionic strength
of a single strong electrolyte, and the relation between the two bases.

## i. Overview

A solution holds finitely many species `i`, indexed by a finite type `ι`, with charge numbers
`zᵢ ∈ ℤ` (charges in units of the elementary charge) and contents `bᵢ`. The ionic strength is
`I = (1/2) ∑ᵢ bᵢ zᵢ²` (`ionicStrength`). The contents are either the molalities `mᵢ`, which give
the molality-basis ionic strength `I_m`, or the amount concentrations `cᵢ`, which give the
concentration-basis ionic strength `I_c`: one definition serves both bases. It takes arbitrary real
contents and arbitrary integer charge numbers, so it needs neither nonnegative contents nor nonzero
charge numbers.

Uncharged species (`zᵢ = 0`) contribute nothing: summing over the charged species alone gives the
same value (`ionicStrength_subtype_ne_zero`). Nonnegative contents give a nonnegative ionic
strength (`ionicStrength_nonneg`).

When every species other than two distinct species `p` and `q` is uncharged, and their contents
are `b_p = ν₊ m` and `b_q = ν₋ m`, as for a single strong electrolyte `A_{ν₊}B_{ν₋}` of molality
`m`, the ionic strength is `(1/2) m (ν₊ z_p² + ν₋ z_q²)`
(`ionicStrength_eq_of_strongElectrolyte`). A uni-univalent electrolyte (`z_p = 1`, `z_q = -1`, both
contents `m`) gives `m`, and a 2:2 electrolyte (`z_p = 2`, `z_q = -2`, both contents `m`) gives
`4 m`.

Scaling every content by `ρ` scales the ionic strength by `ρ`, so contents with `cᵢ = ρ mᵢ` for
every `i` give `I_c = ρ I_m` (`ionicStrength_eq_mul_of_forall_eq_mul`). For amounts `nᵢ` in a
solution of solvent mass `w ≠ 0` and volume `V`, the molalities `nᵢ / w`
(`Chemistry.SolutionComposition.molality`) and the molarities `nᵢ / V`
(`Chemistry.SolutionComposition.molarity`) satisfy `cᵢ = (w / V) mᵢ`, so `I_c = (w / V) I_m`
(`ionicStrength_molarity_eq_mul_molality`); for `V = 0` both sides are `0`, by the convention
`x / 0 = 0`. The approximation of `w / V` by the density of the pure solvent in a dilute solution is
not modelled.

## ii. Key results

- `ionicStrength` : the ionic strength `(1/2) ∑ᵢ bᵢ zᵢ²` of contents `b` and charge numbers `z`.
- `ionicStrength_subtype_ne_zero` : uncharged species do not contribute.
- `ionicStrength_nonneg` : nonnegative contents give a nonnegative ionic strength.
- `ionicStrength_eq_of_strongElectrolyte` : a single strong electrolyte gives
  `(1/2) m (ν₊ z_p² + ν₋ z_q²)`.
- `ionicStrength_eq_of_uniUnivalent`, `ionicStrength_eq_of_biBivalent` : a uni-univalent
  electrolyte gives `m`, and a 2:2 electrolyte gives `4 m`.
- `ionicStrength_eq_mul_of_forall_eq_mul` : proportional contents give proportional ionic
  strengths.
- `ionicStrength_molarity_eq_mul_molality` : the concentration-basis ionic strength of amounts
  `nᵢ` in a solution of solvent mass `w ≠ 0` and volume `V` is `w / V` times their molality-basis
  ionic strength.

## iii. Table of contents

- A. The ionic strength
- B. Single strong electrolytes
- C. The molality and concentration bases

## iv. References

- ATLAS roadmap, *Ionic strength*: the definition, the vanishing contribution of uncharged species,
  the single strong electrolyte and its uni-univalent and 2:2 cases. The nonnegativity and the
  relations between the two bases are derived here.

-/

@[expose] public section

namespace Chemistry.Electrolytes

open Chemistry.SolutionComposition

variable {ι : Type*} [Fintype ι]

/-!

## A. The ionic strength

-/

/-- **Ionic strength of an electrolyte solution.** For finitely many species $i$ with real numbers
$b_i$ and charge numbers $z_i \in \mathbb{Z}$ (charges in units of the elementary charge), the ionic
strength is $I = \frac{1}{2}\sum_i b_i z_i^2$. Taking for $b_i$ the molalities $m_i$ of the species
gives the molality-basis ionic strength $I_m = \frac{1}{2}\sum_i m_i z_i^2$, and taking their amount
concentrations $c_i$ gives the concentration-basis ionic strength
$I_c = \frac{1}{2}\sum_i c_i z_i^2$.

Source: ATLAS roadmap, *Ionic strength*, which states it for ion species, with charge numbers
$z_i \neq 0$ and nonnegative molalities $m_i$ and amount concentrations $c_i$. -/
noncomputable def ionicStrength (b : ι → ℝ) (z : ι → ℤ) : ℝ :=
  1 / 2 * ∑ i, b i * (z i : ℝ) ^ 2

/-- **Uncharged species do not contribute to the ionic strength.** For finitely many species $i$
with real numbers $b_i$ and charge numbers $z_i \in \mathbb{Z}$, the ionic strength
$\frac{1}{2}\sum_i b_i z_i^2$ equals the same expression summed over the charged species alone,
those with $z_i \neq 0$.

Source: ATLAS roadmap, *Ionic strength*, which states it for nonnegative molalities and amount
concentrations. -/
lemma ionicStrength_subtype_ne_zero (b : ι → ℝ) (z : ι → ℤ) :
    ionicStrength (fun i : {i // z i ≠ 0} ↦ b i) (fun i ↦ z i) = ionicStrength b z := by
  have hzero : ∑ i : {i // ¬z i ≠ 0}, b i * (z i : ℝ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [not_not.mp i.2]
  rw [ionicStrength, ionicStrength,
    ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ z i ≠ 0) (fun i ↦ b i * (z i : ℝ) ^ 2), hzero,
    add_zero]

/-- **Nonnegative contents give a nonnegative ionic strength.** For finitely many species $i$
with real numbers $b_i \geq 0$ and charge numbers $z_i \in \mathbb{Z}$, the ionic strength
$\frac{1}{2}\sum_i b_i z_i^2$ is nonnegative.

Source: derived here. -/
lemma ionicStrength_nonneg {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (z : ι → ℤ) :
    0 ≤ ionicStrength b z := by
  unfold ionicStrength
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (sq_nonneg _))

/-!

## B. Single strong electrolytes

-/

/-- **Ionic strength of a single strong electrolyte.** Let finitely many species $i$ have real
numbers $b_i$ and charge numbers $z_i \in \mathbb{Z}$, and let every species other than two
distinct species $p$ and $q$ be uncharged: $z_i = 0$ for every species $i$ other than $p$ and $q$.
If $b_p = \nu_+ m$ and $b_q = \nu_- m$ for real numbers $m$, $\nu_+$ and $\nu_-$, as for the
cation and the anion of a strong electrolyte $\mathrm{A}_{\nu_+}\mathrm{B}_{\nu_-}$ of molality
$m$, then the ionic strength is
$\frac{1}{2}\sum_i b_i z_i^2 = \frac{1}{2} m (\nu_+ z_p^2 + \nu_- z_q^2)$.

Source: ATLAS roadmap, *Ionic strength*, which states it on the molality basis for the cation and
the anion of a strong electrolyte $\mathrm{A}_{\nu_+}\mathrm{B}_{\nu_-}$, with nonnegative
molalities. -/
lemma ionicStrength_eq_of_strongElectrolyte {b : ι → ℝ} {z : ι → ℤ} {p q : ι} {m νp νq : ℝ}
    (hpq : p ≠ q) (hz : ∀ i, i ≠ p → i ≠ q → z i = 0) (hp : b p = νp * m) (hq : b q = νq * m) :
    ionicStrength b z = 1 / 2 * m * (νp * (z p : ℝ) ^ 2 + νq * (z q : ℝ) ^ 2) := by
  rw [ionicStrength, Fintype.sum_eq_add p q hpq fun i hi ↦ by simp [hz i hi.1 hi.2], hp, hq]
  ring

/-- **Ionic strength of a uni-univalent electrolyte.** Let finitely many species $i$ have real
numbers $b_i$ and charge numbers $z_i \in \mathbb{Z}$, and let two distinct species $p$ and $q$ be
the only charged ones, with $z_p = 1$ and $z_q = -1$: $z_i = 0$ for every other species $i$. If
$b_p = b_q = m$ for a real number $m$, then the ionic strength $\frac{1}{2}\sum_i b_i z_i^2$ equals
$m$.

Source: ATLAS roadmap, *Ionic strength*, which states it on the molality basis, with nonnegative
molalities. -/
lemma ionicStrength_eq_of_uniUnivalent {b : ι → ℝ} {z : ι → ℤ} {p q : ι} {m : ℝ} (hpq : p ≠ q)
    (hz : ∀ i, i ≠ p → i ≠ q → z i = 0) (hzp : z p = 1) (hzq : z q = -1) (hp : b p = m)
    (hq : b q = m) : ionicStrength b z = m := by
  rw [ionicStrength_eq_of_strongElectrolyte (νp := 1) (νq := 1) hpq hz (by rw [hp, one_mul])
    (by rw [hq, one_mul]), hzp, hzq]
  push_cast
  ring

/-- **Ionic strength of a 2:2 electrolyte.** Let finitely many species $i$ have real numbers $b_i$
and charge numbers $z_i \in \mathbb{Z}$, and let two distinct species $p$ and $q$ be the only
charged ones, with $z_p = 2$ and $z_q = -2$: $z_i = 0$ for every other species $i$. If
$b_p = b_q = m$ for a real number $m$, then the ionic strength $\frac{1}{2}\sum_i b_i z_i^2$ equals
$4m$.

Source: ATLAS roadmap, *Ionic strength*, which states it on the molality basis, for a $z{:}z$
electrolyte with $z = 2$ and nonnegative molalities. -/
lemma ionicStrength_eq_of_biBivalent {b : ι → ℝ} {z : ι → ℤ} {p q : ι} {m : ℝ} (hpq : p ≠ q)
    (hz : ∀ i, i ≠ p → i ≠ q → z i = 0) (hzp : z p = 2) (hzq : z q = -2) (hp : b p = m)
    (hq : b q = m) : ionicStrength b z = 4 * m := by
  rw [ionicStrength_eq_of_strongElectrolyte (νp := 1) (νq := 1) hpq hz (by rw [hp, one_mul])
    (by rw [hq, one_mul]), hzp, hzq]
  push_cast
  ring

/-!

## C. The molality and concentration bases

-/

/-- **Proportional contents give proportional ionic strengths.** Let finitely many species $i$ have
charge numbers $z_i \in \mathbb{Z}$, and let $c_i$ and $m_i$ be real numbers with $c_i = \rho m_i$
for every $i$, for a real number $\rho$. Then
$\frac{1}{2}\sum_i c_i z_i^2 = \rho \cdot \frac{1}{2}\sum_i m_i z_i^2$; for amount concentrations
$c_i$ and molalities $m_i$, with the concentration-basis ionic strength
$I_c = \frac{1}{2}\sum_i c_i z_i^2$ and the molality-basis ionic strength
$I_m = \frac{1}{2}\sum_i m_i z_i^2$, this reads $I_c = \rho I_m$.

Source: derived here. -/
lemma ionicStrength_eq_mul_of_forall_eq_mul {c m : ι → ℝ} {ρ : ℝ} (h : ∀ i, c i = ρ * m i)
    (z : ι → ℤ) : ionicStrength c z = ρ * ionicStrength m z := by
  simp only [ionicStrength, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The two bases of the ionic strength.** Let finitely many species $i$ have charge numbers
$z_i \in \mathbb{Z}$ and real amounts $n_i$, and let $w \neq 0$ and $V$ be real numbers, a solvent
mass and a solution volume. With the molalities $m_i = n_i / w$ and the amount concentrations
$c_i = n_i / V$, where $x / 0$ is read as $0$, the concentration-basis ionic strength
$I_c = \frac{1}{2}\sum_i c_i z_i^2$ and the molality-basis ionic strength
$I_m = \frac{1}{2}\sum_i m_i z_i^2$ satisfy $I_c = (w / V) I_m$.

Source: derived here. -/
lemma ionicStrength_molarity_eq_mul_molality (n : ι → ℝ) (z : ι → ℤ) {w : ℝ} (hw : w ≠ 0)
    (V : ℝ) :
    ionicStrength (fun i ↦ molarity (n i) V) z =
      w / V * ionicStrength (fun i ↦ molality (n i) w) z := by
  refine ionicStrength_eq_mul_of_forall_eq_mul (fun i ↦ ?_) z
  simp only [molarity, molality]
  field_simp

end Chemistry.Electrolytes
