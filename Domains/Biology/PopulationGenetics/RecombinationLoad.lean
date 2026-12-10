/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Recombination load outside a selected maximal-fitness genotype

Deterministic recombination increases the number of individuals whose genotype differs
from a selected maximal-fitness genotype by at most a factor `1 + r`.

## Main results

* `nonoptimal_count_after_recombination_le`: the nonoptimal count after one deterministic
  recombination step is at most `(1 + r)` times the nonoptimal count before.

## References

* K. Crona, "Recombination and peak jumping", PLoS ONE 13(3) (2018), e0193123,
  Lemma 1, https://doi.org/10.1371/journal.pone.0193123.
-/

@[expose] public section

namespace WantedExt.Biology.RecombinationLoadWanted

open scoped Classical in
private theorem card_split {A : Type*} (L N : ℕ)
    (f : Fin N → Fin L → A) (g_max : Fin L → A)
    (participates : Fin N → Prop) :
    Nat.card { i : Fin N // f i ≠ g_max } =
      Nat.card { i : Fin N // ¬participates i ∧ f i ≠ g_max } +
        Nat.card { i : Fin N // participates i ∧ f i ≠ g_max } := by
  have e1 : { x : { i : Fin N // f i ≠ g_max } // participates x.val } ≃
      { i : Fin N // participates i ∧ f i ≠ g_max } :=
    { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.2⟩, y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e2 : { x : { i : Fin N // f i ≠ g_max } // ¬participates x.val } ≃
      { i : Fin N // ¬participates i ∧ f i ≠ g_max } :=
    { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.2⟩, y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc Nat.card { i : Fin N // f i ≠ g_max }
      = Nat.card ({ x : { i : Fin N // f i ≠ g_max } // participates x.val } ⊕
          { x : { i : Fin N // f i ≠ g_max } // ¬participates x.val }) :=
        Nat.card_congr
          (Equiv.sumCompl
            (fun x : { i : Fin N // f i ≠ g_max } => participates x.val)).symm
    _ = Nat.card { x : { i : Fin N // f i ≠ g_max } // participates x.val } +
          Nat.card { x : { i : Fin N // f i ≠ g_max } // ¬participates x.val } :=
        Nat.card_sum
    _ = Nat.card { i : Fin N // participates i ∧ f i ≠ g_max } +
          Nat.card { i : Fin N // ¬participates i ∧ f i ≠ g_max } := by
        congr 1
        · exact Nat.card_congr e1
        · exact Nat.card_congr e2
    _ = Nat.card { i : Fin N // ¬participates i ∧ f i ≠ g_max } +
          Nat.card { i : Fin N // participates i ∧ f i ≠ g_max } :=
        add_comm _ _

open scoped Classical in
private theorem card_nonpart_eq {A : Type*} (L N : ℕ)
    (before after : Fin N → Fin L → A) (g_max : Fin L → A)
    (participates : Fin N → Prop)
    (hunchanged : ∀ i : Fin N, ¬participates i → after i = before i) :
    Nat.card { i : Fin N // ¬participates i ∧ after i ≠ g_max } =
      Nat.card { i : Fin N // ¬participates i ∧ before i ≠ g_max } :=
  Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    { mp := fun h => ⟨h.1, fun hcon => h.2 ((hunchanged i h.1).trans hcon)⟩
      mpr := fun h => ⟨h.1, fun hcon => h.2 ((hunchanged i h.1).symm.trans hcon)⟩ })

open scoped Classical in
private theorem bound_part_after {A : Type*} (L N K : ℕ)
    (before after : Fin N → Fin L → A) (g_max : Fin L → A)
    (participates : Fin N → Prop)
    (pairing : (Fin K × Bool) ≃ { i : Fin N // participates i })
    (hinheritance : ∀ (p : Fin K) (b : Bool) (l : Fin L),
      after (pairing (p, b)).val l = before (pairing (p, false)).val l ∨
        after (pairing (p, b)).val l = before (pairing (p, true)).val l) :
    Nat.card { i : Fin N // participates i ∧ after i ≠ g_max } ≤
      2 * Nat.card { i : Fin N // participates i ∧ before i ≠ g_max } := by
  have hpair : ∀ x : { i : Fin N // participates i ∧ after i ≠ g_max },
      pairing ((pairing.symm ⟨x.val, x.property.1⟩).1,
        (pairing.symm ⟨x.val, x.property.1⟩).2) = ⟨x.val, x.property.1⟩ :=
    fun x => pairing.apply_symm_apply _
  have hex : ∀ x : { i : Fin N // participates i ∧ after i ≠ g_max },
      ∃ b₀ : Bool,
        before (pairing ((pairing.symm ⟨x.val, x.property.1⟩).1, b₀)).val ≠ g_max := by
    intro x
    by_contra hcon
    have hall : ∀ b₀ : Bool,
        before (pairing ((pairing.symm ⟨x.val, x.property.1⟩).1, b₀)).val = g_max :=
      fun b₀ => by_contra fun hne => hcon ⟨b₀, hne⟩
    have hafter : after x.val = g_max := by
      funext l
      have h := hinheritance (pairing.symm ⟨x.val, x.property.1⟩).1
        (pairing.symm ⟨x.val, x.property.1⟩).2 l
      have hval : (pairing ((pairing.symm ⟨x.val, x.property.1⟩).1,
        (pairing.symm ⟨x.val, x.property.1⟩).2)).val = x.val :=
        congrArg Subtype.val (hpair x)
      rw [hval] at h
      rcases h with h | h
      · rw [h, hall false]
      · rw [h, hall true]
    exact x.property.2 hafter
  have hinj : Function.Injective
      (fun x : { i : Fin N // participates i ∧ after i ≠ g_max } =>
        ((⟨pairing ((pairing.symm ⟨x.val, x.property.1⟩).1,
          Classical.choose (hex x)),
          (pairing ((pairing.symm ⟨x.val, x.property.1⟩).1,
            Classical.choose (hex x))).property,
          Classical.choose_spec (hex x)⟩ :
          { i : Fin N // participates i ∧ before i ≠ g_max }),
        (pairing.symm ⟨x.val, x.property.1⟩).2)) := by
    intro x₁ x₂ hfx
    dsimp only at hfx
    obtain ⟨hq, hb⟩ := Prod.ext_iff.mp hfx
    dsimp only at hq hb
    have hqv := congrArg Subtype.val hq
    dsimp only at hqv
    have hpeq : ((pairing.symm ⟨x₁.val, x₁.property.1⟩).1,
        Classical.choose (hex x₁)) =
        ((pairing.symm ⟨x₂.val, x₂.property.1⟩).1,
          Classical.choose (hex x₂)) := by
      have h := congrArg pairing.symm (Subtype.ext hqv)
      rwa [pairing.symm_apply_apply, pairing.symm_apply_apply] at h
    have hp1 := congrArg Prod.fst hpeq
    dsimp only at hp1
    have hx : x₁.val = x₂.val := by
      have e1 := congrArg Subtype.val (hpair x₁)
      have e2 := congrArg Subtype.val (hpair x₂)
      rw [hp1, hb] at e1
      rw [e2] at e1
      exact e1.symm
    exact Subtype.ext hx
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  rwa [mul_comm] at hle

set_option linter.unusedFintypeInType false in
open scoped Classical in
private theorem card_participation {A : Type*} [Fintype A] (L N : ℕ)
    (before : Fin N → Fin L → A) (g_max : Fin L → A)
    (participates : Fin N → Prop) (r : ℝ)
    (hparticipation : ∀ g : Fin L → A,
      (Nat.card { i : Fin N // participates i ∧ before i = g } : ℝ) =
        r * (Nat.card { i : Fin N // before i = g } : ℝ)) :
    (Nat.card { i : Fin N // participates i ∧ before i ≠ g_max } : ℝ) =
      r * (Nat.card { i : Fin N // before i ≠ g_max } : ℝ) := by
  have eQ : { i : Fin N // participates i ∧ before i ≠ g_max } ≃
      Σ g : { g : Fin L → A // g ≠ g_max },
        { i : Fin N // participates i ∧ before i = g.val } :=
    { toFun := fun x => ⟨⟨before x.val, x.property.2⟩, ⟨x.val, x.property.1, rfl⟩⟩
      invFun := fun y => ⟨y.2.val, y.2.property.1,
        fun hcon => y.1.property (y.2.property.2.symm.trans hcon)⟩
      left_inv := fun _ => rfl
      right_inv := fun y => by
        obtain ⟨⟨g, _⟩, ⟨i, _, h⟩⟩ := y
        have h' : before i = g := h
        subst h'
        rfl }
  have eB : { i : Fin N // before i ≠ g_max } ≃
      Σ g : { g : Fin L → A // g ≠ g_max }, { i : Fin N // before i = g.val } :=
    { toFun := fun x => ⟨⟨before x.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun y =>
        ⟨y.2.val, fun hcon => y.1.property (y.2.property.symm.trans hcon)⟩
      left_inv := fun _ => rfl
      right_inv := fun y => by
        obtain ⟨⟨g, _⟩, ⟨i, h⟩⟩ := y
        have h' : before i = g := h
        subst h'
        rfl }
  have hQ : Nat.card { i : Fin N // participates i ∧ before i ≠ g_max } =
      ∑ g : { g : Fin L → A // g ≠ g_max },
        Nat.card { i : Fin N // participates i ∧ before i = g.val } :=
    (Nat.card_congr eQ).trans Nat.card_sigma
  have hB : Nat.card { i : Fin N // before i ≠ g_max } =
      ∑ g : { g : Fin L → A // g ≠ g_max },
        Nat.card { i : Fin N // before i = g.val } :=
    (Nat.card_congr eB).trans Nat.card_sigma
  have hpart : ∀ g : { g : Fin L → A // g ≠ g_max },
      (Nat.card { i : Fin N // participates i ∧ before i = g.val } : ℝ) =
        r * (Nat.card { i : Fin N // before i = g.val } : ℝ) :=
    fun g => hparticipation g.val
  calc ((Nat.card { i : Fin N // participates i ∧ before i ≠ g_max } : ℝ))
      = ∑ g : { g : Fin L → A // g ≠ g_max },
          (Nat.card { i : Fin N // participates i ∧ before i = g.val } : ℝ) := by
        rw [hQ, Nat.cast_sum]
    _ = ∑ g : { g : Fin L → A // g ≠ g_max },
          r * (Nat.card { i : Fin N // before i = g.val } : ℝ) :=
        Finset.sum_congr rfl fun g _ => hpart g
    _ = r * ∑ g : { g : Fin L → A // g ≠ g_max },
          (Nat.card { i : Fin N // before i = g.val } : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = r * (Nat.card { i : Fin N // before i ≠ g_max } : ℝ) := by
        rw [hB, Nat.cast_sum]

set_option linter.unusedFintypeInType false in
/-- Deterministic recombination increases the number of individuals whose genotype differs
from a selected maximal-fitness genotype by at most a factor `1 + r`. Genotypes have `L` loci
over a finite allele alphabet. Exactly proportion `r` of every initial genotype class
participates, and `pairing` assigns each participant to exactly one of the two slots of a pair.
Each pair is replaced by two offspring inheriting each allele from one of its parents;
nonparticipants remain unchanged. The participation equality and pairing data express the
integer-count and pairing feasibility conditions without rounding. Other fitness maximizers
are counted whenever their genotype differs from `g_max`; uniqueness is not assumed.

Source: K. Crona, "Recombination and peak jumping", PLoS ONE 13(3) (2018), e0193123,
Lemma 1, https://doi.org/10.1371/journal.pone.0193123. -/
public theorem nonoptimal_count_after_recombination_le
    {A : Type*} [Fintype A] (L N K : ℕ)
    (w : (Fin L → A) → ℝ) (g_max : Fin L → A)
    (hmax : ∀ g, w g ≤ w g_max)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (before after : Fin N → Fin L → A) (participates : Fin N → Prop)
    (hparticipation : ∀ g : Fin L → A,
      (Nat.card {i : Fin N // participates i ∧ before i = g} : ℝ) =
        r * (Nat.card {i : Fin N // before i = g} : ℝ))
    (pairing : (Fin K × Bool) ≃ {i : Fin N // participates i})
    (hinheritance : ∀ (p : Fin K) (b : Bool) (l : Fin L),
      after (pairing (p, b)).val l = before (pairing (p, false)).val l ∨
        after (pairing (p, b)).val l = before (pairing (p, true)).val l)
    (hunchanged : ∀ i : Fin N, ¬ participates i → after i = before i) :
    (Nat.card {i : Fin N // after i ≠ g_max} : ℝ) ≤
      (1 + r) * (Nat.card {i : Fin N // before i ≠ g_max} : ℝ) := by
  have _ := hmax
  have _ := hr0
  have _ := hr1
  have hA := card_split L N after g_max participates
  have hB := card_split L N before g_max participates
  have hS := card_nonpart_eq L N before after g_max participates hunchanged
  have hR := bound_part_after L N K before after g_max participates pairing hinheritance
  have hN : Nat.card { i : Fin N // after i ≠ g_max } ≤
      Nat.card { i : Fin N // before i ≠ g_max } +
        Nat.card { i : Fin N // participates i ∧ before i ≠ g_max } := by
    omega
  have hQ := card_participation L N before g_max participates r hparticipation
  calc ((Nat.card { i : Fin N // after i ≠ g_max } : ℝ))
      ≤ (Nat.card { i : Fin N // before i ≠ g_max } : ℝ) +
          (Nat.card { i : Fin N // participates i ∧ before i ≠ g_max } : ℝ) := by
        exact_mod_cast hN
    _ = (Nat.card { i : Fin N // before i ≠ g_max } : ℝ) +
          r * (Nat.card { i : Fin N // before i ≠ g_max } : ℝ) := by
        rw [hQ]
    _ = (1 + r) * (Nat.card { i : Fin N // before i ≠ g_max } : ℝ) := by
        ring

end WantedExt.Biology.RecombinationLoadWanted
