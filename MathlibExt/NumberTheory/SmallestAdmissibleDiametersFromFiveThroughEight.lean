/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
import Mathlib

/-! # The smallest diameters of admissible sets of five through eight integers -/

namespace MetaMathlibExt
open Finset
private def upper : Fin 4 → ℤ :=
  ![12, 16, 20, 26]

private def size (i : Fin 4) :=
  i.val + 5

private def sol : Fin 4 → Finset (Finset ℤ) :=
  ![{{0, 2, 6, 8, 12}, {0, 4, 6, 10, 12}}, {{0, 4, 6, 10, 12, 16}},
    {{0, 2, 6, 8, 12, 18, 20}, {0, 2, 8, 12, 14, 18, 20}},
    {{0, 2, 6, 8, 12, 18, 20, 26}, {0, 2, 6, 12, 14, 20, 24, 26},
      {0, 6, 8, 14, 18, 20, 24, 26}}]

private def pool (d : ℤ) :=
  (Icc 0 d).filter (fun a ↦ (2 : ℤ) ∣ a)

private theorem evenH {h : Finset ℤ} (ok : IsAdmissibleFinset h) (z : (0 : ℤ) ∈ h) {v : ℤ}
    (hv : v ∈ h) : (2 : ℤ) ∣ v := by
  obtain ⟨r, hr⟩ := ok 2 Nat.prime_two
  have u : (0 : ZMod 2) ≠ r := by simpa using hr 0 z
  have v0 : (v : ZMod 2) = 0 :=
    (by decide +kernel : ∀ a b : ZMod 2, 0 ≠ b → a ≠ b → a = 0) _ r u (hr v hv)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp v0

private def result (i : Fin 4) :=
  ((pool (upper i)).powersetCard (size i)).filter (fun h ↦ (0 : ℤ) ∈ h ∧ IsAdmissibleFinset h)

private theorem search : ∀ i : Fin 4, result i = sol i := by decide +kernel

private theorem attained : ∀ i : Fin 4, (sol i).Nonempty ∧ ∀ h ∈ sol i, upper i ∈ h := by
  decide +kernel

private theorem classify (i : Fin 4) (h : Finset ℤ) :
    (h.card = size i ∧ (0 : ℤ) ∈ h ∧ h ⊆ Icc 0 (upper i) ∧ IsAdmissibleFinset h) ↔
      h ∈ sol i := by
  rw [← search, result, mem_filter, mem_powersetCard]; constructor
  · rintro ⟨c, z, b, ok⟩;
    exact ⟨⟨(fun t ht ↦ mem_filter.mpr ⟨b ht, evenH ok z ht⟩), c⟩, z, ok⟩
  · rintro ⟨⟨sub, c⟩, z, ok⟩; exact ⟨c, z, (fun t ht ↦ (mem_filter.mp (sub ht)).1), ok⟩

private def shifted (h : Finset ℤ) (a : ℤ) :=
  h.image (fun x ↦ x - a)

private theorem translation (h : Finset ℤ) (a : ℤ) :
    IsAdmissibleFinset (shifted h a) ↔ IsAdmissibleFinset h := by
  constructor
  · intro ok p pp; obtain ⟨r, hr⟩ := ok p pp; refine ⟨r + a, ?_⟩; intro x hx eq;
    apply hr (x - a) (mem_image.mpr ⟨x, hx, rfl⟩); push_cast; rw [eq]; ring
  · intro ok p pp; obtain ⟨r, hr⟩ := ok p pp; refine ⟨r - a, ?_⟩; rintro _ hv e;
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv; rw [Int.cast_sub] at e;
    exact hr x hx (sub_left_injective e)

private theorem least (i : Fin 4) (h : Finset ℤ) (a b : ℤ) (ha : a ∈ h) (hb : b ∈ h)
    (bd : h ⊆ Icc a b) (c : h.card = size i) (ok : IsAdmissibleFinset h) :
    upper i ≤ b - a ∧ (b - a = upper i ↔ shifted h a ∈ sol i) := by
  have sc : (shifted h a).card = size i :=
    (card_image_of_injective _ (sub_left_injective (b := a))).trans c
  have sz : (0 : ℤ) ∈ shifted h a := mem_image.mpr ⟨a, ha, sub_self _⟩
  have sm (t : ℤ) (ht : t ∈ shifted h a) : 0 ≤ t ∧ t ≤ b - a := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht; have := mem_Icc.mp (bd hx); omega
  have f (l : b - a ≤ upper i) : shifted h a ∈ sol i :=
    (classify _ _).mp
      ⟨sc, sz, (fun t ht ↦ mem_Icc.mpr ⟨(sm t ht).1, (sm t ht).2.trans l⟩),
        (translation h a).mpr ok⟩
  have g (l : shifted h a ∈ sol i) : b - a = upper i := by
    have low : upper i ≤ b - a := (sm _ ((attained i).2 _ l)).2
    have bound := (classify _ _).mpr l;
    have u : b - a ∈ shifted h a := mem_image.mpr ⟨b, hb, rfl⟩;
    have := (mem_Icc.mp (bound.2.2.1 u)).2; omega
  exact ⟨le_of_not_gt (fun lt ↦ lt.ne (g (f lt.le))), ⟨fun eq ↦ f eq.le, g⟩⟩

/-- **Smallest admissible diameters for five through eight offsets**

Subtract the least offset from each element. For sizes $5,6,7,8$ the least diameters are
$12,16,20,26$. Keeping reflections distinct, the normalized minimizers are:
for five, $\{0,2,6,8,12\}$ and $\{0,4,6,10,12\}$; for six, $\{0,4,6,10,12,16\}$;
for seven, $\{0,2,6,8,12,18,20\}$ and $\{0,2,8,12,14,18,20\}$;
for eight, $\{0,2,6,8,12,18,20,26\}$, $\{0,2,6,12,14,20,24,26\}$ and
$\{0,6,8,14,18,20,24,26\}$. An admissible set misses a residue at every prime.
After normalization all offsets are even, so the small-prime admissibility test on the
finite interval certifies both the lower bounds and every equality case.

Source: Andrew Granville, [Primes in intervals of bounded length](https://arxiv.org/pdf/1410.8400#page=5),
§§1.2–1.3, pp. 4–5, the local obstruction test and narrowest-set question. The four
classifications follow by finite enumeration. -/
public theorem smallest_admissible_diameters_from_five_through_eight :
    let d : Fin 4 → ℤ := ![12, 16, 20, 26]
    let sets : Fin 4 → Finset (Finset ℤ) :=
      ![{{0, 2, 6, 8, 12}, {0, 4, 6, 10, 12}}, {{0, 4, 6, 10, 12, 16}},
        {{0, 2, 6, 8, 12, 18, 20}, {0, 2, 8, 12, 14, 18, 20}},
        {{0, 2, 6, 8, 12, 18, 20, 26}, {0, 2, 6, 12, 14, 20, 24, 26},
          {0, 6, 8, 14, 18, 20, 24, 26}}]
    ∀ i : Fin 4,
      (sets i).Nonempty ∧
        (∀ s : Finset ℤ,
            s ∈ sets i ↔
              s.card = i.val + 5 ∧ (0 : ℤ) ∈ s ∧ s ⊆ Icc 0 (d i) ∧ IsAdmissibleFinset s) ∧
          (∀ s ∈ sets i, d i ∈ s) ∧
            ∀ (s : Finset ℤ) (u v : ℤ),
              u ∈ s →
                v ∈ s →
                  s ⊆ Icc u v →
                    s.card = i.val + 5 →
                      IsAdmissibleFinset s →
                        d i ≤ v - u ∧ (v - u = d i ↔ s.image (fun x ↦ x - u) ∈ sets i) :=
  by intro d s i; exact ⟨(attained i).1, fun x ↦ (classify i x).symm, (attained i).2, least i⟩

end MetaMathlibExt
