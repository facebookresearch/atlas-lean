/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

namespace MetaMathlibExt

@[expose] public section

/-- Coefficient uniqueness for two vectors where the second is not a scalar
multiple of the first (and the first is nonzero). -/
private lemma affindep_unique {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hind : ∀ c : ℝ, c • u ≠ v)
    {a₁ b₁ a₂ b₂ : ℝ} (heq : a₁ • u + b₁ • v = a₂ • u + b₂ • v) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : (a₁ - a₂) • u + (b₁ - b₂) • v = 0 := by
    have hsub : (a₁ • u + b₁ • v) - (a₂ • u + b₂ • v) = 0 := sub_eq_zero.mpr heq
    have hexpand : (a₁ • u + b₁ • v) - (a₂ • u + b₂ • v)
        = (a₁ - a₂) • u + (b₁ - b₂) • v := by module
    rwa [hexpand] at hsub
  by_cases hb : b₁ - b₂ = 0
  · have ha : a₁ - a₂ = 0 := by
      have h1 : (a₁ - a₂) • u = 0 := by
        have h := h0
        rw [hb, zero_smul, add_zero] at h
        exact h
      rcases smul_eq_zero.mp h1 with h | h
      · linarith
      · exact absurd h hu
    exact ⟨by linarith, by linarith⟩
  · exfalso
    have h1 : (b₁ - b₂) • v = (-(a₁ - a₂)) • u := by
      have hexpand : ((a₁ - a₂) • u + (b₁ - b₂) • v) - (a₁ - a₂) • u
          = (b₁ - b₂) • v := by module
      have hexpand2 : (0 : EuclideanSpace ℝ (Fin 2)) - (a₁ - a₂) • u
          = (-(a₁ - a₂)) • u := by module
      have hsub : ((a₁ - a₂) • u + (b₁ - b₂) • v) - (a₁ - a₂) • u
          = 0 - (a₁ - a₂) • u := by rw [h0]
      rwa [hexpand, hexpand2] at hsub
    have key2 : (b₁ - b₂) • v
        = (b₁ - b₂) • ((((b₁ - b₂)⁻¹ * (-(a₁ - a₂))) • u)) := by
      rw [h1, ← mul_smul, mul_inv_cancel_left₀ hb]
    have hcancel : (b₁ - b₂) • (v - (((b₁ - b₂)⁻¹ * (-(a₁ - a₂))) • u)) = 0 := by
      rw [smul_sub, key2, sub_self]
    rcases smul_eq_zero.mp hcancel with h | h
    · exact False.elim (hb h)
    · exact hind _ (sub_eq_zero.mp h).symm

/-- If $P - X = a (Y - X)$ and $Y - P = b (Y - X)$ with $Y \ne X$, then $a + b = 1$. -/
private lemma coeff_sum_eq_one {X P Y : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hXY : Y - X ≠ 0)
    (ha : P - X = a • (Y - X)) (hb : Y - P = b • (Y - X)) : a + b = 1 := by
  apply smul_left_injective ℝ hXY
  change (a + b) • (Y - X) = (1 : ℝ) • (Y - X)
  rw [add_smul, one_smul, ← ha, ← hb]
  abel

/-- **Menelaus's theorem, general form.** Let $A$, $B$, $C$ be points of the Euclidean plane
$\mathbb{R}^2$ with $A \ne B$ and $C$ not on the line $AB$. Let $D$, $E$, $F$ be points and
let $\alpha, \alpha', \beta, \beta', \gamma, \gamma'$ be real numbers with
$F - A = \alpha (B - A)$, $B - F = \alpha' (B - A)$, $D - B = \beta (C - B)$,
$C - D = \beta' (C - B)$, $E - C = \gamma (A - C)$, $A - E = \gamma' (A - C)$, and
$\alpha', \beta', \gamma' \ne 0$. Then $F$ lies on the line through $D$ and $E$ if and only if
$\frac{\alpha}{\alpha'} \cdot \frac{\beta}{\beta'} \cdot \frac{\gamma}{\gamma'} = -1$.

The numbers $\alpha, \alpha', \beta, \beta', \gamma, \gamma'$ are the signed ratios $AF/AB$,
$FB/AB$, $BD/BC$, $DC/BC$, $CE/CA$, $EA/CA$, so the product is the classical signed ratio
product $\frac{AF}{FB} \cdot \frac{BD}{DC} \cdot \frac{CE}{EA}$. -/
theorem menelaus_general {A B C D E F : EuclideanSpace ℝ (Fin 2)} {AF FB BD DC CE EA : ℝ}
    (hnc : ¬ ∃ t : ℝ, AffineMap.lineMap A B t = C) (hAB : A ≠ B)
    (hFAv : F - A = AF • (B - A)) (hBFv : B - F = FB • (B - A))
    (hDBv : D - B = BD • (C - B)) (hCDv : C - D = DC • (C - B))
    (hECv : E - C = CE • (A - C)) (hAEv : A - E = EA • (A - C))
    (hFB0 : FB ≠ 0) (hDC0 : DC ≠ 0) (hEA0 : EA ≠ 0) :
    (∃ t : ℝ, AffineMap.lineMap D E t = F) ↔ (AF / FB) * (BD / DC) * (CE / EA) = -1 := by
  have hBC : B ≠ C := fun h => hnc ⟨1, by rw [AffineMap.lineMap_apply_one, h]⟩
  have hAC : A ≠ C := fun h => hnc ⟨0, by rw [AffineMap.lineMap_apply_zero, h]⟩
  set u : EuclideanSpace ℝ (Fin 2) := B - A with hu_def
  set v : EuclideanSpace ℝ (Fin 2) := C - A with hv_def
  have hu : u ≠ 0 := by
    rw [hu_def]
    exact sub_ne_zero.mpr (Ne.symm hAB)
  have hind : ∀ c : ℝ, c • u ≠ v := by
    intro c hc
    apply hnc
    refine ⟨c, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    have hC : C = A + c • u := by
      rw [hv_def] at hc
      rw [hc, add_sub_cancel]
    rw [hC, hu_def]
    module
  have hCB : C - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hBC)
  have hAC' : A - C ≠ 0 := sub_ne_zero.mpr hAC
  have hsumF : AF + FB = 1 := coeff_sum_eq_one hu hFAv hBFv
  have hsumD : BD + DC = 1 := coeff_sum_eq_one hCB hDBv hCDv
  have hsumE : CE + EA = 1 := coeff_sum_eq_one hAC' hECv hAEv
  have hDA : D - A = (1 - BD) • u + BD • v := by
    have e1 : D - A = (D - B) + (B - A) := by abel
    rw [e1, hDBv, hu_def, hv_def]
    have e2 : (C - B : EuclideanSpace ℝ (Fin 2)) = (C - A) - (B - A) := by abel
    rw [e2]
    module
  have hEA : E - A = (1 - CE) • v := by
    have e : E - A = (E - C) + (C - A) := by abel
    rw [e, hECv, hv_def]
    have eAC : (A - C : EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • (C - A) := by module
    rw [eAC]
    module
  have eFB : FB = 1 - AF := by linarith
  have eDC : DC = 1 - BD := by linarith
  have eEA : EA = 1 - CE := by linarith
  have lhs : F - D = (AF - (1 - BD)) • u + (-BD) • v := by
    have eFD : F - D = (F - A) - (D - A) := by abel
    rw [eFD, hFAv, hDA]
    module
  have rhs : ∀ t : ℝ,
      t • (E - D) = (-(t * (1 - BD))) • u + (t * ((1 - CE) - BD)) • v := by
    intro t
    have eED : E - D = (E - A) - (D - A) := by abel
    rw [eED, hEA, hDA]
    module
  simp only [eFB, eDC, eEA] at hFB0 hDC0 hEA0 ⊢
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero hFB0 hDC0) hEA0)]
  have hN_iff : AF * BD * CE + (1 - AF) * (1 - BD) * (1 - CE) = 0 ↔
      (AF - (1 - BD)) * ((1 - CE) - BD) = (1 - BD) * BD :=
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  constructor
  · rintro ⟨t, ht⟩
    have hFt : F - D = t • (E - D) := by
      rw [← ht]
      exact AffineMap.lineMap_vsub_left D E t
    rw [lhs, rhs t] at hFt
    obtain ⟨hα, hβ⟩ := affindep_unique hu hind hFt
    have elim : (AF - (1 - BD)) * ((1 - CE) - BD) = (1 - BD) * BD := by
      have h2 : (-(t * (1 - BD))) * ((1 - CE) - BD)
          = (1 - BD) * (-(t * ((1 - CE) - BD))) := by ring
      rw [hα, h2, ← hβ, neg_neg]
    linear_combination hN_iff.mpr elim
  · intro hprod
    have elim : (AF - (1 - BD)) * ((1 - CE) - BD) = (1 - BD) * BD :=
      hN_iff.mp (by linear_combination hprod)
    have hDC' : (-(1 - BD)) ≠ 0 := neg_ne_zero.mpr hDC0
    set t : ℝ := (AF - (1 - BD)) / (-(1 - BD)) with ht_def
    refine ⟨t, ?_⟩
    have hq : t * (1 - BD) = -(AF - (1 - BD)) := by
      rw [ht_def, div_mul_eq_mul_div, div_eq_iff hDC']
      ring
    have htα : AF - (1 - BD) = -(t * (1 - BD)) := by rw [hq, neg_neg]
    have htβ : -BD = t * ((1 - CE) - BD) := by
      rw [ht_def, div_mul_eq_mul_div, elim]
      have h3 : ((1 - BD) * BD) / (-(1 - BD)) = -BD := by
        rw [div_neg, mul_div_cancel_left₀ BD hDC0]
      rw [h3]
    have hFt : t • (E - D) = F - D := by
      rw [rhs t, ← htα, ← htβ, ← lhs]
    rw [AffineMap.lineMap_apply_module', hFt, sub_add_cancel]

/-- **Menelaus's theorem.** Let $A$, $B$, $C$ be pairwise distinct points of the Euclidean plane
$\mathbb{R}^2$ with $C$ not on the line $AB$. Let $D$, $E$, $F$ be points on the lines $BC$, $CA$
and $AB$ respectively, with $D \ne B$, $D \ne C$, $E \ne C$, $E \ne A$, $F \ne A$ and $F \ne B$.
Let $\alpha, \alpha', \beta, \beta', \gamma, \gamma'$ be real numbers with
$F - A = \alpha (B - A)$, $B - F = \alpha' (B - A)$, $D - B = \beta (C - B)$,
$C - D = \beta' (C - B)$, $E - C = \gamma (A - C)$, $A - E = \gamma' (A - C)$, and
$\alpha', \beta', \gamma' \ne 0$. Then $F$ lies on the line through $D$ and $E$ if and only if
$\frac{\alpha}{\alpha'} \cdot \frac{\beta}{\beta'} \cdot \frac{\gamma}{\gamma'} = -1$.

The numbers $\alpha, \alpha', \beta, \beta', \gamma, \gamma'$ are the signed ratios $AF/AB$,
$FB/AB$, $BD/BC$, $DC/BC$, $CE/CA$, $EA/CA$, so the product is the classical signed ratio
product $\frac{AF}{FB} \cdot \frac{BD}{DC} \cdot \frac{CE}{EA}$. The incidence hypotheses,
$B \ne C$, $A \ne C$ and the conditions that $D$, $E$, $F$ avoid the vertices follow from the
other hypotheses or are not needed; they keep the shape of the classical statement.

Proves `Wanted` entry `menelaus`.

Source: https://en.wikipedia.org/wiki/Menelaus%27s_theorem (statement menelaus-s1).
-/
theorem menelaus :
    ∀ (A B C D E F : EuclideanSpace ℝ (Fin 2)) (AF FB BD DC CE EA : ℝ),
      (¬ ∃ t : ℝ, AffineMap.lineMap A B t = C) →
      A ≠ B → B ≠ C → A ≠ C →
      (∃ tD : ℝ, AffineMap.lineMap B C tD = D) →
      (∃ tE : ℝ, AffineMap.lineMap C A tE = E) →
      (∃ tF : ℝ, AffineMap.lineMap A B tF = F) →
      D ≠ B → D ≠ C → E ≠ C → E ≠ A → F ≠ A → F ≠ B →
      (F - A = AF • (B - A)) →
      (B - F = FB • (B - A)) →
      (D - B = BD • (C - B)) →
      (C - D = DC • (C - B)) →
      (E - C = CE • (A - C)) →
      (A - E = EA • (A - C)) →
      FB ≠ 0 → DC ≠ 0 → EA ≠ 0 →
      ((∃ t : ℝ, AffineMap.lineMap D E t = F) ↔ (AF / FB) * (BD / DC) * (CE / EA) = -1) := by
  intro A B C D E F AF FB BD DC CE EA hnc hAB _ _ _ _ _ _ _ _ _ _ _ hFAv hBFv hDBv hCDv hECv
    hAEv hFB0 hDC0 hEA0
  exact menelaus_general hnc hAB hFAv hBFv hDBv hCDv hECv hAEv hFB0 hDC0 hEA0

end

end MetaMathlibExt
