/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section

open Filter Topology
open scoped BigOperators

namespace InformationTheory

private abbrev WordOrbits (G A : Type*) [Group G] [MulAction G A] (n : ℕ) :=
  MulAction.orbitRel.Quotient G (Fin n → A)

private def relabelCode (G A : Type*) [Group G] [MulAction G A] (n M : ℕ) : Prop :=
  ∃ (enc : Fin M → Fin n → A) (dec : (Fin n → A) → Fin M),
    ∀ (g : G) (m : Fin M), dec (fun i => g • enc m i) = m

private theorem orbit_optimum (G A : Type*) [Group G] [Finite A] [MulAction G A]
    (n : ℕ) :
    IsGreatest {M : ℕ | relabelCode G A n M} (Nat.card (WordOrbits G A n)) := by
  classical
  let _ := Fintype.ofFinite A
  let Q := WordOrbits G A n
  let _ : Fintype Q := Fintype.ofFinite _
  let proj : (Fin n → A) → Q := Quotient.mk (MulAction.orbitRel G (Fin n → A))
  have hmove (g : G) (w : Fin n → A) : proj (g • w) = proj w :=
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  let e : Q ≃ Fin (Nat.card Q) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  constructor
  · refine ⟨fun m => (e.symm m).out, fun w => e (proj w), ?_⟩
    intro g m
    change e (proj (g • (e.symm m).out)) = m
    rw [hmove]
    exact (congrArg e (Quotient.out_eq (e.symm m))).trans (e.apply_symm_apply m)
  · rintro M ⟨enc, dec, good⟩
    have hinj : Function.Injective (fun m => proj (enc m)) := by
      intro i j hij
      have he : proj (enc i) = proj (enc j) := hij
      have horb : enc i ∈ MulAction.orbit G (enc j) :=
        MulAction.orbitRel_apply.mp (Quotient.exact he)
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp horb
      have hi : dec (enc i) = i := by simpa using good (1 : G) i
      calc
        i = dec (enc i) := hi.symm
        _ = dec (g • enc j) := congrArg dec hg.symm
        _ = j := good g j
    have h := Nat.card_le_card_of_injective (fun m => proj (enc m)) hinj
    simpa only [Nat.card_fin] using h

private theorem fixed_word_card (G A : Type*) [Group G] [MulAction G A]
    (g : G) (n : ℕ) :
    Nat.card (MulAction.fixedBy (Fin n → A) g) =
      Nat.card (MulAction.fixedBy A g) ^ n := by
  let e : MulAction.fixedBy (Fin n → A) g ≃ (Fin n → MulAction.fixedBy A g) :=
    { toFun := fun w i => ⟨w.val i, MulAction.mem_fixedBy.mpr
        (congrFun (MulAction.mem_fixedBy.mp w.property) i)⟩
      invFun := fun w => ⟨fun i => (w i).val, MulAction.mem_fixedBy.mpr
        (funext fun i => MulAction.mem_fixedBy.mp (w i).property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private theorem orbit_sum (G A : Type*) [Group G] [Fintype G] [Finite A]
    [MulAction G A] (n : ℕ) :
    Nat.card (WordOrbits G A n) * Nat.card G =
      ∑ g : G, Nat.card (MulAction.fixedBy A g) ^ n := by
  classical
  let _ := Fintype.ofFinite A
  let _ : Fintype (WordOrbits G A n) := Fintype.ofFinite _
  let _ (g : G) : Fintype (MulAction.fixedBy (Fin n → A) g) := Fintype.ofFinite _
  calc
    _ = ∑ g : G, Nat.card (MulAction.fixedBy (Fin n → A) g) := by
      simpa only [Nat.card_eq_fintype_card] using
        (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin n → A)).symm
    _ = _ := Finset.sum_congr rfl fun g _ => fixed_word_card G A g n

/-- **Zero-error coding under an unknown alphabet relabeling.**
Let a finite group $G$ act on a nonempty finite alphabet $A$. In a block of $n$ uses,
one unknown $g\in G$ transforms every transmitted symbol $a_i$ to $ga_i$.
The same encoder and decoder must work for every $g$. The greatest
zero-error message count $N_n$ is the number of diagonal $G$-orbits of
words. It satisfies $N_n|G|=\sum_g|\operatorname{Fix}_A(g)|^n$ and
$\log(N_n)/n\to\log|A|$ in nats. The finite count also includes the empty
block. The action need not be faithful or transitive.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Exercise IV.19, p. 465, asks for the compound-DMC capacity with a single
encoder and decoder; Exercise IV.8(a), p. 462, asks for universal
achievability for a finite channel family. The zero-error construction,
converse, and exact orbit formula for the relabeling family are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem compound_relabeling_orbit_code (G A : Type*) [Group G] [Fintype G]
    [Finite A] [Nonempty A] [MulAction G A] :
    let N := fun n => Nat.card (MulAction.orbitRel.Quotient G (Fin n → A))
    (∀ n : ℕ,
      IsGreatest {M : ℕ | ∃ (enc : Fin M → Fin n → A) (dec : (Fin n → A) → Fin M),
        ∀ (g : G) (m : Fin M), dec (fun i => g • enc m i) = m} (N n) ∧
      N n * Nat.card G = ∑ g : G, Nat.card (MulAction.fixedBy A g) ^ n) ∧
    Tendsto (fun n : ℕ => Real.log (N n : ℝ) / (n : ℝ)) atTop
      (𝓝 (Real.log (Nat.card A : ℝ))) := by
  classical
  let N := fun n => Nat.card (WordOrbits G A n)
  refine ⟨fun n => ⟨orbit_optimum G A n, orbit_sum G A n⟩, ?_⟩
  have hA : 0 < (Nat.card A : ℝ) := by exact_mod_cast (Nat.card_pos (α := A))
  have hG : 0 < (Nat.card G : ℝ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hN (n : ℕ) : 0 < (N n : ℝ) := by
    let _ : Nonempty (WordOrbits G A n) :=
      ⟨Quotient.mk _ (fun _ : Fin n => Classical.choice ‹Nonempty A›)⟩
    exact_mod_cast (Nat.card_pos (α := WordOrbits G A n))
  have upper (n : ℕ) : N n ≤ Nat.card A ^ n := by
    have h : Nat.card (WordOrbits G A n) ≤ Nat.card (Fin n → A) :=
      Nat.card_le_card_of_surjective (Quotient.mk (MulAction.orbitRel G (Fin n → A)))
        Quotient.mk_surjective
    simpa only [Nat.card_fun, Nat.card_fin] using h
  have lower (n : ℕ) : Nat.card A ^ n ≤ N n * Nat.card G := by
    have h1 : Nat.card (MulAction.fixedBy A (1 : G)) = Nat.card A := by
      rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
    calc
      Nat.card A ^ n = Nat.card (MulAction.fixedBy A (1 : G)) ^ n := by rw [h1]
      _ ≤ ∑ g : G, Nat.card (MulAction.fixedBy A g) ^ n :=
        Finset.single_le_sum (fun g _ => Nat.zero_le (Nat.card (MulAction.fixedBy A g) ^ n))
          (Finset.mem_univ (1 : G))
      _ = _ := (orbit_sum G A n).symm
  let gap (n : ℕ) := (n : ℝ) * Real.log (Nat.card A : ℝ) - Real.log (N n : ℝ)
  have bounds (n : ℕ) : 0 ≤ gap n ∧ gap n ≤ Real.log (Nat.card G : ℝ) := by
    have hu : (N n : ℝ) ≤ (Nat.card A : ℝ) ^ n := by exact_mod_cast upper n
    have hl : (Nat.card A : ℝ) ^ n ≤ (N n : ℝ) * (Nat.card G : ℝ) := by
      exact_mod_cast lower n
    have h₁ := Real.log_le_log (hN n) hu
    have h₂ := Real.log_le_log (pow_pos hA n) hl
    rw [Real.log_pow] at h₁ h₂
    rw [Real.log_mul (hN n).ne' hG.ne'] at h₂
    dsimp only [gap]
    constructor <;> linarith
  have hzero : Tendsto (fun n : ℕ => gap n / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (bounds n).1 (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right (bounds n).2 (Nat.cast_nonneg _))
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Nat.card G : ℝ)))
  have hlim : Tendsto
      (fun n : ℕ => Real.log (Nat.card A : ℝ) - gap n / (n : ℝ))
      atTop (𝓝 (Real.log (Nat.card A : ℝ))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := Real.log (Nat.card A : ℝ))).sub hzero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change Real.log (Nat.card A : ℝ) - gap n / (n : ℝ) = Real.log (N n : ℝ) / (n : ℝ)
  dsimp only [gap]
  field_simp [hn']; ring

end InformationTheory
