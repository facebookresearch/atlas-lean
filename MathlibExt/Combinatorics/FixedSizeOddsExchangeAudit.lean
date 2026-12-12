/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Product odds on a fixed-cardinality slice

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan studies independent
repeated trials. The fixed-size conditioning, exchange audit and identifiability of relative odds
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FixedSizeOddsExchangeAudit
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Product weight of a size-conditioned nomination set.** Up to a common
normalizer, a subset of independent nominees with given positive odds has weight equal
to the product of their odds. Restricting to one cardinality removes no additional
label-dependent factor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan analyzes independent
trials. The fixed-size product readout is used here to audit relative odds. -/
noncomputable def weight (w : I → ℝ) (S : Finset I) := ∏ i ∈ S,w i

private theorem connected {g : Finset I → ℝ} {k : ℕ}
    (exchange : ∀ B : Finset I,B.card=k → ∀ i ∉ B,∀ j ∉ B,g (insert i B)=g (insert j B))
    (S T : Finset I) (sz : S.card=k+1) (tz : T.card=k+1) : g S=g T := by
  classical
  suffices ∀ n (U : Finset I), (U \ T).card=n → U.card=k+1 → g U=g T by exact this _ S rfl sz
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U len card; by_cases eq : U=T; · rw [eq]
    have left : (U \ T).Nonempty := by
      by_contra! empty; have sub := sdiff_eq_empty_iff_subset.mp empty
      exact eq (eq_of_subset_of_card_le sub (by omega))
    have right : (T \ U).Nonempty := by
      by_contra! empty; have sub := sdiff_eq_empty_iff_subset.mp empty
      exact eq (eq_of_subset_of_card_le sub (by omega)).symm
    obtain ⟨i,hi⟩ := left; obtain ⟨j,hj⟩ := right
    let B := U.erase i; let V := insert j B
    have inu := (mem_sdiff.mp hi).1; have notT := (mem_sdiff.mp hi).2
    have inT := (mem_sdiff.mp hj).1; have notU := (mem_sdiff.mp hj).2
    have eqV : V \ T=(U \ T).erase i := by ext t; simp [V,B]; grind
    have small : (V \ T).card<n := by
      rw [eqV,card_erase_of_mem hi,← len]; have := card_pos.mpr ⟨i,hi⟩; omega
    have bc : B.card=k := by dsimp [B]; rw [card_erase_of_mem inu,card]; omega
    have jb : j ∉ B := fun h ↦ notU (mem_of_mem_erase h)
    have uv := exchange B bc i (by simp [B]) j jb
    rw [show insert i B=U from insert_erase inu] at uv
    exact uv.trans (ih _ small V rfl (by dsimp [V]; rw [card_insert_of_notMem jb,bc]))

/-- **Exchange audit and identification of relative odds.** Consider a strictly
positive table on the subsets of size $k+1$. For reference label $o$ and each $i$,
choose a size-$k$ background avoiding both labels. The ratio of the two one-label
completions defines the recovered odds of $i$ relative to $o$. One normalizer represents
the whole table with these positive odds exactly when every permissible one-label swap
has the predicted cross-product ratio. Any other positive product representation has
these same relative odds. The supplied backgrounds exist for every interior slice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan studies independent
repetitions. Recovery of conditioned product odds from swap ratios and the global consistency
test are proved here. -/
theorem audit (k : ℕ) (o : I) (A : I → Finset I) (sz : ∀ i, (A i).card = k)
    (off : ∀ i, i ∉ A i ∧ o ∉ A i) (T : Finset I → ℝ)
    (tp : ∀ S : Finset I, S.card = k + 1 → 0 < T S) :
    let w := fun i ↦ T (insert i (A i))/T (insert o (A i))
    (∀ i,0<w i) ∧ w o=1 ∧
      ((∃ c : ℝ,0<c ∧ ∀ S : Finset I,S.card=k+1 → T S=c*weight w S) ↔
        ∀ B : Finset I,B.card=k → ∀ i ∉ B,∀ j ∉ B,T (insert i B)*w j=T (insert j B)*w i) ∧
      ∀ v : I → ℝ,(∀ i,0<v i) → ∀ c : ℝ,0<c → (∀ S : Finset I,S.card=k+1 → T S=c*weight v S) →
        ∀ i,w i=v i/v o := by
  classical
  intro w
  have card (B : Finset I) (s : B.card=k) i (h : i ∉ B) : (insert i B).card=k+1 := by
    rw [card_insert_of_notMem h,s]
  have positive i : 0<w i :=
    div_pos (tp _ (card _ (sz i) i (off i).1)) (tp _ (card _ (sz i) o (off i).2))
  have prod (v : I → ℝ) B i (h : i ∉ B) : weight v (insert i B)=v i*weight v B := prod_insert h
  refine ⟨positive,div_self (tp _ (card _ (sz o) o (off o).2)).ne',⟨?_,?_⟩,?_⟩
  · rintro ⟨c,_,f⟩ B s i hi j hj
    rw [f _ (card _ s i hi),f _ (card _ s j hj),prod _ _ i hi,prod _ _ j hj]; ring
  · intro ex; let ratio := fun S ↦ T S/weight w S
    have wp S : 0<weight w S := prod_pos (fun i _ ↦ positive i)
    have swap (B : Finset I) (s : B.card=k) i (hi : i ∉ B) j (hj : j ∉ B) :
        ratio (insert i B)=ratio (insert j B) := by
      dsimp only [ratio]; rw [prod w B i hi,prod w B j hj]
      field_simp [(positive i).ne',(positive j).ne',(wp B).ne']
      linear_combination ex B s i hi j hj
    let O := insert o (A o); have oc : O.card=k+1 := card _ (sz o) o (off o).2
    refine ⟨ratio O,div_pos (tp _ oc) (wp _),?_⟩; intro S sc
    have h := connected swap S O sc oc; exact (div_eq_iff (wp S).ne').mp h
  · intro v pos c cp f i; dsimp [w]
    rw [f _ (card _ (sz i) i (off i).1),f _ (card _ (sz i) o (off i).2),
      prod _ _ i (off i).1,prod _ _ o (off i).2]
    have h : 0<weight v (A i) := prod_pos (fun j _ ↦ pos j)
    field_simp [cp.ne',h.ne',(pos o).ne']

end MathlibExt.Combinatorics.FixedSizeOddsExchangeAudit
