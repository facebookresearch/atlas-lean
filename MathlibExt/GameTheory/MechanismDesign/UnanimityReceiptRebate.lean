/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Own-report-independent refunds of a unanimity receipt -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnanimityReceiptRebate
open Finset

/-- **Total refunds without using a recipient's own participation report.** Reports
are binary. In a finite roster $R$, let $S$ list those reporting participation.
For each person sum the signed refund allotted as a function of the other positive
reports alone. Refunds are real and may have either sign; no anonymity or sign
restriction is imposed on individual transfers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, describes unanimity
on a specified coalition. The refund restrictions are specified here. -/
def paid {A : Type*} [DecidableEq A] (R : Finset A) (b : A → Finset A → ℝ) (S : Finset A) :=
  ∑ i ∈ R, b i (S.erase i)

/-- **The optimal worst shortfall in refunding a unanimity receipt is a power of one half.**
For any finite roster of $n$ participants, the service receives one unit when all
participate and zero otherwise. Over all signed, possibly personalized refunds not
using the recipient's own report, the smallest uniform absolute budget discrepancy
is $2^{-n}$. At that bound every profile has the same discrepancy magnitude: the
receipt less refunds is positive for an even number of absent participants and
negative for an odd number. The aggregate optimal refund table is forced even
though the individual shares of these refunds need not be.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, concerns a coalition
requiring all designated members. The best uniform refund and its signs are derived here. -/
theorem discrepancy {A : Type*} [DecidableEq A] (R : Finset A) :
    let E := fun (T : Finset A) b S => (if S=T then (1 : ℝ) else 0) - paid T b S
    let K := fun T : Finset A => (1 / 2 : ℝ) ^ T.card
    let Z := fun (T S : Finset A) => (-1 : ℝ) ^ (T.card - S.card) * K T
    (∃ b,∀ S ⊆ R, E R b S=Z R S) ∧
      (∀ b d, (∀ S ⊆ R,|E R b S|≤d) → K R≤d) ∧
      ∀ b, (∀ S ⊆ R,|E R b S|≤K R) → ∀ S ⊆ R, E R b S=Z R S := by
  classical
  intro E K Z
  induction R using Finset.induction_on with
  | empty =>
    have base b S (s : S ⊆ (∅ : Finset A)) : E ∅ b S=1 := by
      have h : S=∅ := subset_empty.mp s; simp [h, E, paid]
    refine ⟨⟨fun _ _ => 0, fun S h => by rw [base _ _ h]; simp [Z, K]⟩, ?_, ?_⟩
    · intro b d h; have z := h ∅ Subset.rfl; rw [base _ _ Subset.rfl, abs_one] at z
      simpa [K] using z
    · intro b _ S h; rw [base _ _ h]; simp [Z, K]
  | insert a R na ih =>
    let T := insert a R
    have half : K T=K R / 2 := by dsimp [K, T]; rw [card_insert_of_notMem na, pow_succ]; ring
    have ns S (s : S ⊆ R) : a ∉ S := fun h => na (s h)
    have sgn S (s : S ⊆ R) : Z T (insert a S)=Z R S / 2 ∧ Z T S= -(Z R S / 2) := by
      have ca := card_le_card s; have nz := ns S s
      dsimp only [Z]; rw [half]; dsimp [T]; rw [card_insert_of_notMem na, card_insert_of_notMem nz]
      rw [show R.card + 1 - (S.card + 1)=R.card - S.card by omega,
        show R.card + 1 - S.card=(R.card - S.card) + 1 by omega, pow_succ]; constructor <;> ring
    have parts S (s : S ⊆ T) : ∃ U ⊆ R, S=U ∨ S=insert a U := by
      by_cases m : a ∈ S
      · refine ⟨S.erase a, ?_, Or.inr (insert_erase m).symm⟩
        intro j hj; exact (mem_insert.mp (s (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      · refine ⟨S, ?_, Or.inl rfl⟩; intro j hj
        exact (mem_insert.mp (s hj)).resolve_left (fun e => m (e ▸ hj))
    have yes S (s : S ⊆ R) : (if insert a S=T then (1 : ℝ) else 0)=(if S=R then 1 else 0) := by
      have iff : insert a S=T ↔ S=R := by
        constructor
        · intro h; have z := congrArg (fun F : Finset A => F.erase a) h
          simpa [T, ns S s, na] using z
        · rintro rfl; rfl
      simp only [iff]
    have no S (s : S ⊆ R) : S≠T := fun e => ns S s (e ▸ mem_insert_self ..)
    have on b S (s : S ⊆ R) : E T b (insert a S)=(if S=R then 1 else 0) - b a S-
        ∑ i ∈ R, b i (insert a (S.erase i)) := by
      dsimp only [E, paid]; rw [yes S s]; dsimp [T]; rw [sum_insert na, erase_insert (ns S s)]
      have eq : (∑ i ∈ R, b i ((insert a S).erase i))=∑ i ∈ R, b i (insert a (S.erase i)) := by
        apply sum_congr rfl; intro i hi; apply congrArg (b i)
        exact erase_insert_of_ne (show a≠i from fun eq => na (eq.symm ▸ hi))
      rw [eq]; ring
    have off b S (s : S ⊆ R) : E T b S= -b a S - paid R b S := by
      dsimp only [E, paid]; simp only [no S s,↓reduceIte]; dsimp [T]
      rw [sum_insert na, erase_eq_of_notMem (ns S s)]; ring
    let dif := fun (b : A → Finset A → ℝ) i U => b i (insert a U) - b i U
    have diff b S (s : S ⊆ R) : E R (dif b) S=E T b (insert a S) - E T b S := by
      rw [on b S s, off b S s]; dsimp [E, paid, dif]; rw [sum_sub_distrib]; ring
    have pass b d (h : ∀ S ⊆ T,|E T b S|≤d) S (s : S ⊆ R) : |E R (dif b) S|≤2 * d := by
      have v := h (insert a S) (Finset.insert_subset_insert a s)
      have w := h S (s.trans (subset_insert ..))
      rw [diff b S s]; exact (abs_sub ..).trans (by linarith only [v, w])
    obtain ⟨⟨b, hb⟩, low, rigid⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · let g := fun (i : A) (S : Finset A) => if i=a then Z R S / 2 else
          if a ∈ S then b i (S.erase a) else 0
      have bottom S (s : S ⊆ R) : paid R g S=0 := by
        apply sum_eq_zero; intro i hi; have ne : i≠a := fun eq => na (eq ▸ hi)
        have absent : a ∉ S.erase i := fun m => ns S s (mem_erase.mp m).2
        simp [g, ne, absent]
      have top S (s : S ⊆ R) : (∑ i ∈ R, g i (insert a (S.erase i)))=paid R b S := by
        apply sum_congr rfl; intro i hi; have ne : i≠a := fun eq => na (eq ▸ hi)
        have absent : a ∉ S.erase i := fun m => ns S s (mem_erase.mp m).2
        simp [g, ne, absent]
      refine ⟨g, ?_⟩; intro S sub; obtain ⟨U, u, e|e⟩ := parts S sub
      · rw [e, off g U u, bottom U u, (sgn U u).2]; simp [g]
      · rw [e, on g U u, top U u, (sgn U u).1]; have eq := hb U u; dsimp [E] at eq
        simp only [g,↓reduceIte]; linarith only [eq]
    · intro b d h; have z := low (dif b) (2 * d) (pass b d h); rw [half]; linarith only [z]
    · intro b h; have hh S (s : S ⊆ R) : |E R (dif b) S|≤K R := by
        have q := pass b _ h S s; rw [half] at q; linarith only [q]
      intro S sub; obtain ⟨U, u, hU⟩ := parts S sub; have eq := rigid (dif b) hh U u
      rw [diff b U u] at eq
      have plus := abs_le.mp (h (insert a U) (Finset.insert_subset_insert a u))
      have minus := abs_le.mp (h U (u.trans (subset_insert ..)))
      rw [half] at plus minus
      have sign : Z R U=K R ∨ Z R U= -K R := by
        dsimp [Z]; rcases Nat.even_or_odd (R.card - U.card) with e|o
        · left; rw [e.neg_one_pow, one_mul]
        · right; rw [o.neg_one_pow, neg_one_mul]
      rcases hU with e|e
      · rw [e, (sgn U u).2]
        rcases sign with z|z <;> linarith only [eq, z, plus.1, plus.2, minus.1, minus.2]
      · rw [e, (sgn U u).1]
        rcases sign with z|z <;> linarith only [eq, z, plus.1, plus.2, minus.1, minus.2]

end MathlibExt.GameTheory.UnanimityReceiptRebate
