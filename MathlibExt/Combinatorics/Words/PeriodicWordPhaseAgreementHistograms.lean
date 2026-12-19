/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Phase agreement of two periodically repeated finite words -/

@[expose] public section
namespace PeriodMatch
open Finset

/-- **A cyclic read uses the position modulo the length of a nonempty word.**
Positions begin at zero; the word need not have least period equal to its length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subwords, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word indices. The periodic read is local. Defined here. -/
def read {A : Type*} {m : Nat} (x : Fin m → A) (pos : 0 < m) (i : Nat) :=
  x ⟨i%m,Nat.mod_lt _ pos⟩

/-- **A residue histogram counts occurrences of a letter in one congruence class.**
The phase shifts the word being read, not the residue class used to index the table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subwords, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies letter positions. Defined here. -/
def hist {A : Type*} [DecidableEq A] {m : Nat} (x : Fin m → A) (pos : 0 < m)
    (g phase r : Nat) (a : A) := ((univ : Finset (Fin m)).filter
      (fun i => i.val%g=r ∧ read x pos (i.val+phase)=a)).card

/-- **Changing phase only rotates the residue rows of a word's unshifted histogram.**
When $g$ divides the word length, the row at residue $r$ after a shift of $d$ is
the unshifted row at $r+d$ modulo $g$. Thus one table per word suffices for all phases.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subwords, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the indexing convention. The rotation identity is local. Proved here. -/
theorem rotate {A : Type*} [DecidableEq A] {m g : Nat} (x : Fin m → A) (hm : 0 < m)
    (div : g ∣ m) (d : Nat) (r : Fin g) (a : A) :
    hist x hm g d r a=hist x hm g 0 ((r.val+d)%g) a := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let shift : Fin m := ⟨d%m,Nat.mod_lt _ hm⟩
  let rot := Equiv.addRight shift
  have val (i : Fin m) : (rot i).val=(i.val+d)%m := by
    change (i+shift).val=_; rw [Fin.val_add]; exact Nat.add_mod_mod ..
  apply card_equiv rot; intro i
  simp only [mem_filter,mem_univ,true_and,Nat.add_zero]
  have sym : read x hm (rot i).val=read x hm (i.val+d) := by simp [read,val]
  rw [sym,val,Nat.mod_mod_of_dvd _ div]; apply and_congr_left; intro _
  constructor
  · intro e; have z : i.val ≡ r.val [MOD g] := Eq.trans e (Nat.mod_eq_of_lt r.isLt).symm
    exact z.add_right d
  · intro e; exact Eq.trans ((Nat.ModEq.refl d).add_right_cancel e) (Nat.mod_eq_of_lt r.isLt)

/-- **The synchronous agreement count at any phase is a dot product of residue histograms.**
Put $g=\gcd(m,n)$. During a full joint period, a left index and an unshifted right
index occur together exactly once if they have the same residue modulo $g$, and not
at all otherwise. Grouping those pairs by residue and common letter gives the count.
Perfect agreement is equivalent to equality on every compatible pair, not to equality
of the unshifted words or their ordinary letter histograms.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subwords, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word indices. The phase-resolved count is local. Proved here. -/
theorem agreement {A : Type*} [Fintype A] [DecidableEq A] {m n : Nat}
    (x : Fin m → A) (y : Fin n → A) (hm : 0 < m) (hn : 0 < n) (d : Nat) :
    let g := m.gcd n; let L := m.lcm n
    let hits := (range L).filter (fun t => read x hm t=read y hn (t+d))
    hits.card=(∑ r : Fin g,∑ a : A,hist x hm g 0 r a*hist y hn g d r a) ∧
      (hits.card=L ↔ ∀ i : Fin m,∀ j : Fin n,i.val%g=j.val%g → x i=read y hn (j.val+d)) := by
  classical
  intro g L hits
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  let idx (t : Nat) : Fin m × Fin n := (⟨t%m,Nat.mod_lt _ hm⟩,⟨t%n,Nat.mod_lt _ hn⟩)
  let seen := (univ : Finset (Fin m × Fin n)).filter
    (fun q => q.1.val%g=q.2.val%g ∧ x q.1=read y hn (q.2.val+d))
  have align (t) : read y hn ((t%n)+d)=read y hn (t+d) := by simp [read,Nat.mod_add_mod]
  have consistent (t) : (idx t).1.val%g=(idx t).2.val%g := by
    dsimp only [idx,g]; rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  have visit (i : Fin m) (j : Fin n) (h : i.val%g=j.val%g) :
      ∃ t < L,idx t=(i,j) := by
    let t := Nat.chineseRemainder' (show i.val ≡ j.val [MOD m.gcd n] from h)
    refine ⟨t.val,Nat.chineseRemainder'_lt_lcm h hm.ne' hn.ne',Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · exact Eq.trans t.property.1 (Nat.mod_eq_of_lt i.isLt)
    · exact Eq.trans t.property.2 (Nat.mod_eq_of_lt j.isLt)
  have count : hits.card=seen.card := by
    apply card_bij (fun t _ => idx t)
    · intro t tm; exact mem_filter.mpr ⟨mem_univ _,consistent t,by
        rw [show (idx t).2.val=t%n from rfl,align]; exact (mem_filter.mp tm).2⟩
    · intro t tm u um eq
      have em : t ≡ u [MOD m] := congrArg (fun q : Fin m × Fin n => q.1.val) eq
      have en : t ≡ u [MOD n] := congrArg (fun q : Fin m × Fin n => q.2.val) eq
      exact (Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨em,en⟩).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp tm).1) (mem_range.mp (mem_filter.mp um).1)
    · rintro ⟨i,j⟩ h; obtain ⟨res,sym⟩ := (mem_filter.mp h).2
      obtain ⟨t,lt,e⟩ := visit i j res
      refine ⟨t,mem_filter.mpr ⟨mem_range.mpr lt,?_⟩,e⟩
      change x (idx t).1=_; rw [←align,show (idx t).1=i from congrArg Prod.fst e]
      exact (congrArg (fun j : Fin n => read y hn (j.val+d)) (congrArg Prod.snd e)).symm ▸ sym
  let key (q : Fin m × Fin n) : Fin g × A := (⟨q.1.val%g,Nat.mod_lt _ hg⟩,x q.1)
  constructor
  · rw [count,card_eq_sum_card_fiberwise (s:=seen) (t:=univ) (f:=key) (fun _ _ => mem_univ _),
        Fintype.sum_prod_type]; apply sum_congr rfl; intro r _; apply sum_congr rfl; intro a _
    let X := (univ : Finset (Fin m)).filter (fun i => i.val%g=r.val ∧ x i=a)
    let Y := (univ : Finset (Fin n)).filter (fun j => j.val%g=r.val ∧ read y hn (j.val+d)=a)
    have pairs : seen.filter (fun q => key q=(r,a))=X ×ˢ Y := by
      ext ⟨i,j⟩; simp [seen,key,X,Y,Fin.ext_iff]; grind
    rw [pairs,card_product]; simp [X,Y,hist,read,Nat.mod_eq_of_lt]
  · have bound : hits ⊆ range L := filter_subset ..
    have sized : hits.card=L ↔ hits=range L :=
      ⟨fun eq => eq_of_subset_of_card_le bound (by simp [eq]),fun eq => by simp [eq]⟩
    rw [sized]; constructor
    · intro eq i j res; obtain ⟨t,lt,e⟩ := visit i j res
      have tm : t ∈ hits := eq ▸ mem_range.mpr lt; have z := (mem_filter.mp tm).2
      change x (idx t).1=read y hn (t+d) at z; rw [←align] at z
      change x (idx t).1=read y hn ((idx t).2.val+d) at z; simpa only [e] using z
    · intro ok; apply Subset.antisymm bound; intro t tm; refine mem_filter.mpr ⟨tm,?_⟩
      exact (ok (idx t).1 (idx t).2 (consistent t)).trans (align t)

end PeriodMatch
