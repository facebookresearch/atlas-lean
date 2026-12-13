/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Enrolling an earlier advance in a residual estate -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EndowedEstateEnrollment
open Finset

/-- **Share of a participant who enrolls an earlier advance.** A positive residual
estate $E$ goes to a nonempty pool of equal claimants. Each participant adds its
whole advance $a_i$; the resulting fund is divided equally among participants.
A nonparticipant keeps its advance and receives none of the residual estate.
Only nonempty pools are compared as ways to distribute the estate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
payoffs. The enrollment rule and the treatment of advances are specified here. -/
def share {I : Type*} (a : I → ℝ) (E : ℝ) (S : Finset I) := (E+∑ i ∈ S, a i) / (S.card : ℝ)

/-- **Stable enrollment attains the lowest participant share among all nonempty pools.**
Take equal heirs with fixed advances and compare finite pools. There is a positive
residual estate. An enrolled heir can withdraw for its advance; an outsider can
join and receive its recalculated share. A nonempty pool admits no strictly
profitable individual change exactly when its share is globally smallest. At
that share, all lower-advance heirs must participate, all higher-advance heirs
must stay out, and equality is permitted on either side. Every stable pool pays
every heir the same amount. Following any joint change leaving a nonempty pool,
an heir whose membership did not change cannot lose.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the unilateral
choice comparison. The pooling characterization and the outsider guarantee are derived here. -/
theorem enrollment {I : Type*} [DecidableEq I] (a : I → ℝ) (E : ℝ)
    (estate : 0 < E) (S : Finset I) (enrolled : S.Nonempty) :
    let h := share a E
    let earn := fun T i => if i ∈ T then h T else a i
    let stable := fun T => (∀ i ∈ T, a i≤h T) ∧ ∀ i ∉ T, h (insert i T)≤a i
    (stable S ↔ ∀ T : Finset I, T.Nonempty → h S≤h T) ∧
      (stable S ↔ (∀ i ∈ S, a i≤h S) ∧ ∀ i ∉ S, h S≤a i) ∧
      (stable S → (∀ T : Finset I, T.Nonempty → stable T → ∀ i, earn S i=earn T i) ∧
        ∀ T : Finset I, T.Nonempty → ∀ i, (i ∈ S ↔ i ∈ T) → earn S i≤earn T i) := by
  intro h earn stable
  let net := fun T x => E+∑ i ∈ T, (a i - x)
  have pos (T : Finset I) (hn : T.Nonempty) : (0 : ℝ)<T.card := by exact_mod_cast card_pos.mpr hn
  have zero T (hn : T.Nonempty) : net T (h T)=0 := by
    have eq : h T * (T.card : ℝ)=E+∑ i ∈ T, a i := div_mul_cancel₀ _ (pos T hn).ne'
    dsimp [net]; rw [sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul]; linarith only [eq]
  have sign T (hn : T.Nonempty) x : 0≤net T x ↔ x≤h T := by
    dsimp [net, h, share]; rw [sum_sub_distrib, le_div_iff₀ (pos T hn)]
    simp only [sum_const, nsmul_eq_mul]; constructor <;> intro e <;> linarith only [e]
  have cutoff T (hn : T.Nonempty) : stable T ↔ (∀ i ∈ T, a i≤h T) ∧ ∀ i ∉ T, h T≤a i := by
    have outside i (hi : i ∉ T) : h (insert i T)≤a i ↔ h T≤a i := by
      dsimp [h, share]; rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add_one]
      rw [div_le_iff₀ (by linarith [pos T hn]), div_le_iff₀ (pos T hn)]
      constructor <;> intro e <;> linarith
    exact and_congr_right (fun _ => forall_congr' (fun i => forall_congr' (fun hi => outside i hi)))
  have minimal T (hn : T.Nonempty) : stable T ↔ ∀ R : Finset I, R.Nonempty → h T≤h R := by
    rw [cutoff T hn]; constructor
    · rintro ⟨low, high⟩ R hr; apply (sign _ hr _).1; rw [← zero T hn]
      dsimp only [net]; apply add_le_add_right
      have convert (F : Finset I) (sub : F ⊆ T ∪ R) :
          (∑ i ∈ T ∪ R, if i ∈ F then a i - h T else 0)=∑ i ∈ F, (a i - h T) := by
        rw [sum_ite_mem]; rw [inter_eq_right.mpr sub]
      rw [← convert T subset_union_left,← convert R subset_union_right]
      apply sum_le_sum; intro i _; split_ifs <;> first
        | linarith only [low i (by assumption)]
        | linarith only [high i (by assumption)]
    · intro all; have nn R : 0≤net R (h T) := by
        rcases R.eq_empty_or_nonempty with e|e
        · rw [e]; simpa [net] using estate.le
        · exact (sign R e _).2 (all R e)
      constructor
      · intro i hi; have z := zero T hn; have ge := nn (T.erase i)
        have eq := sum_erase_add (s := T) (fun j => a j - h T) hi
        dsimp only [net] at ge z; linarith only [eq, ge, z]
      · intro i hi; have ge := nn (insert i T); have z := zero T hn
        dsimp only [net] at ge z; rw [sum_insert hi] at ge; linarith only [ge, z]
  refine ⟨minimal S enrolled, cutoff S enrolled, ?_⟩; intro ss
  have pay T (hn : T.Nonempty) (st : stable T) i : earn T i=max (a i) (h T) := by
    obtain ⟨l, r⟩ := (cutoff T hn).1 st; dsimp [earn]; split_ifs with hi
    · exact (max_eq_right (l _ hi)).symm
    · exact (max_eq_left (r _ hi)).symm
  constructor
  · intro T hn st i; rw [pay S enrolled ss, pay T hn st]
    rw [le_antisymm ((minimal S enrolled).1 ss T hn) ((minimal T hn).1 st S enrolled)]
  · intro T hn i e; dsimp [earn]; by_cases live : i ∈ S
    · simp only [live, e.mp live,↓reduceIte]; exact (minimal S enrolled).1 ss T hn
    · have absent : i ∉ T := fun hi => live (e.mpr hi)
      simp only [live, absent,↓reduceIte, le_refl]

end MathlibExt.GameTheory.EndowedEstateEnrollment
