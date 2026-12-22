/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Random-start clockwise choices calibrated by one anchor -/

@[expose] public section
namespace AnchorScan
open Finset

/-- **A competitor beats the anchor with probability equal to its cumulative arc mass.**
Starting at the anchor returns the anchor. Starting strictly after it but no later
than the competitor returns that competitor; other starts reach the anchor first.
The competitor positions are numbered from zero beyond the anchor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. This scan observation is local. Defined here. -/
def arc (g : Nat → ℚ) (t : Nat) := ∑ k ∈ range t,g k

/-- **A hidden circle realizes an anchor row with positive starting mass at every named site.**
The permutation sends clockwise position to competitor name. Entries of the mass
array beyond the competitors do not matter. The anchor has the remaining mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the finite random
model. The row experiment is local. Defined here. -/
def Fits {n : Nat} (R : Fin n → ℚ) (p : Equiv.Perm (Fin n)) (g : Nat → ℚ) :=
  (∀ k < n,0 < g k) ∧ arc g n < 1 ∧ ∀ j,R (p j)=arc g (j.val+1)

/-- **Distinct interior anchor shares recover the entire clockwise layout and its starting masses.**
Sort competitors by increasing observed share. Consecutive differences from zero are
their starting masses in that order; the remainder belongs to the anchor. Conversely
any distinct shares strictly between zero and one can be realized, with uniqueness
on every actual site. The empty competitor set leaves all mass at the anchor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random choices.
The inverse criterion and uniqueness are local. Proved here. -/
theorem identify {n : Nat} (R : Fin n → ℚ) :
    ((∃ p g,Fits R p g) ↔ Function.Injective R ∧ ∀ i,0 < R i ∧ R i < 1) ∧
      ∀ p g,Fits R p g → ∀ q h,Fits R q h → p=q ∧ (∀ k < n,g k=h k) ∧ arc g n=arc h n := by
  classical
  have next (g : Nat → ℚ) k : arc g (k+1)=arc g k+g k := sum_range_succ ..
  have inc {g : Nat → ℚ} (pos : ∀ k < n,0 < g k) {i j : Nat} (lt : i<j) (jn : j ≤ n) :
      arc g i<arc g j := by
    induction j with
    | zero => omega
    | succ j ih => rw [next]; by_cases eq : i=j
                   · subst j; linarith [pos i (by omega)]
                   · linarith [ih (by omega) (by omega),pos j (by omega)]
  have sorted {p g} (ok : Fits R p g) : StrictMono (fun i => R (p i)) := by
    intro i j ij; change R (p i)<R (p j); rw [ok.2.2,ok.2.2]; exact inc ok.1 (by omega) (by omega)
  have recovers {p q g h} (a : Fits R p g) (b : Fits R q h) : p=q := by
    have left : StrictMono (fun i => q.symm (p i)) := by
      intro i j lt; apply (sorted b).lt_iff_lt.mp; simpa using sorted a lt
    have right : StrictMono (fun i => p.symm (q i)) := by
      intro i j lt; apply (sorted a).lt_iff_lt.mp; simpa using sorted b lt
    apply Equiv.ext; intro i; have l := left.id_le i; have r := right.id_le (q.symm (p i))
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,id_eq] at l r
    have e := le_antisymm l r; exact ((congrArg q e).trans (q.apply_symm_apply _)).symm
  constructor
  · constructor
    · rintro ⟨p,g,fit⟩; constructor
      · intro i j eq
        have e := (sorted fit).injective (a₁:=p.symm i) (a₂:=p.symm j) (by simpa using eq)
        exact p.symm.injective e
      · intro i; let j := p.symm i; have eq := fit.2.2 j; rw [p.apply_symm_apply i] at eq
        have l := inc fit.1 (i:=0) (j:=j.val+1) (by omega) (by omega)
        have u : arc g (j.val+1) ≤ arc g n := by
          rcases lt_or_eq_of_le (show j.val+1 ≤ n by omega) with lt|e
          · exact (inc fit.1 lt le_rfl).le
          · rw [e]
        have z0 : arc g 0=0 := by simp [arc]
        rw [eq]; exact ⟨z0 ▸ l,lt_of_le_of_lt u fit.2.1⟩
    · rintro ⟨inj,bounds⟩
      let V := univ.image R; let t : Fin n → V := fun i => ⟨R i,mem_image_of_mem _ (mem_univ _)⟩
      have bij : Function.Bijective t := ⟨fun _ _ e => inj (congrArg Subtype.val e),by
        rintro ⟨v,m⟩; obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact ⟨i,rfl⟩⟩
      let order := V.orderIsoOfFin (show V.card=n by simp [V,card_image_of_injective _ inj])
      let p := order.toEquiv.trans (Equiv.ofBijective t bij).symm
      have val (i : Fin n) : R (p i)=(order i).val :=
        congrArg Subtype.val ((Equiv.ofBijective t bij).apply_symm_apply _)
      have mono : StrictMono (fun i => R (p i)) := fun i j lt => by
        change R (p i)<R (p j); rw [val,val]; exact order.strictMono lt
      let s := fun k : Nat => if hk : 0 < k ∧ k ≤ n then R (p ⟨k-1,by omega⟩) else 0
      let g := fun k => s (k+1)-s k
      have z : s 0=0 := by simp [s]
      have at' (i : Fin n) : s (i.val+1)=R (p i) := by simp [s,i.isLt]
      have sum k : arc g k=s k := by
        induction k with
        | zero => simpa [arc] using z.symm
        | succ k ih => rw [next,ih]; dsimp [g]; ring
      refine ⟨p,g,?_,?_,fun i => (at' i).symm.trans (sum _).symm⟩
      · intro k kn; dsimp [g]; apply sub_pos.mpr; rw [at' (⟨k,kn⟩ : Fin n)]
        cases k with
        | zero => rw [z]; exact (bounds _).1
        | succ k => rw [at' (⟨k,by omega⟩ : Fin n)]; exact mono (by change k<k+1; omega)
      · rw [sum]; by_cases e : n=0
        · simp [e,s]
        · have q := (bounds (p ⟨n-1,by omega⟩)).2; simpa [s,e,Nat.pos_of_ne_zero e] using q
  · intro p g good q h ok; have same := recovers good ok; subst q
    have eq {k : Nat} (hk : k ≤ n) : arc g k=arc h k := by
      cases k with
      | zero => rfl
      | succ k => exact (good.2.2 (⟨k,by omega⟩ : Fin n)).symm.trans (ok.2.2 _)
    refine ⟨rfl,?_,eq le_rfl⟩; intro k kn
    have a := eq (show k+1 ≤ n by omega); rw [next,next,eq kn.le] at a; linarith

end AnchorScan
