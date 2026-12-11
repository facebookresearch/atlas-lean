/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private def side (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => let n := side c r
           (1 + n * n * n ^ r * c ^ r * c)*n
private theorem side_pos (c r : ℕ) : 0 < side c r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih => dsimp only [side]; positivity
private abbrev Pattern (c r n : ℕ) := Fin n × Fin n × (Fin r → Fin n) × (Fin r → Fin c) × Fin c
private def Fan {c r n : ℕ} (z : ℕ → ℕ → Fin c) (p : Pattern c r n) : Prop :=
  let (x,y,d,col,v) := p
  Function.Injective col ∧ z x y = v ∧ ∀ i, 0 < (d i).val ∧ x.val+(d i).val < n ∧
    y.val+(d i).val < n ∧ z (x.val+(d i).val) y = col i ∧ z x (y.val+(d i).val) = col i
private def Corner {c : ℕ} (z : ℕ → ℕ → Fin c) (n : ℕ) : Prop := ∃ x y d : ℕ,
  0 < d ∧ x+d < n ∧ y+d < n ∧ z x y = z (x+d) y ∧ z x y = z x (y+d)
private lemma fan_or_corner (c r : ℕ) (z : ℕ → ℕ → Fin c) :
    Corner z (side c r) ∨ ∃ p : Pattern c r (side c r), Fan z p := by
  classical
  induction r generalizing z with
  | zero =>
    exact Or.inr ⟨(⟨0,Nat.zero_lt_one⟩,⟨0,Nat.zero_lt_one⟩,Fin.elim0,Fin.elim0,z 0 0),
      (fun i => i.elim0),rfl,(fun i => i.elim0)⟩
  | succ r ih =>
    let n := side c r; let K := 1 + n * n * n ^ r * c ^ r * c
    have size : side c (r+1) = K*n := rfl
    have step (i : Fin K) (x : Fin n) : i.val*n+x.val < K*n := by
      calc _ < i.val*n+n := Nat.add_lt_add_left x.isLt _
           _ = (i.val+1)*n := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
    let rev (b : Fin K) : Fin K := ⟨K-1-b.val,by have := b.isLt; omega⟩
    let localC (b : Fin K) (x y : ℕ) := z (b.val*n+x) ((rev b).val*n+y)
    by_cases h : Corner z (side c (r+1))
    · exact Or.inl h
    have localP (b : Fin K) : ∃ p : Pattern c r n, Fan (localC b) p := by
      rcases ih (localC b) with ⟨x,y,d,hd,hx,hy,h1,h2⟩|yes
      · apply False.elim (h ?_); refine ⟨b.val*n+x,(rev b).val*n+y,d,hd,?_,?_,?_,?_⟩
        · simpa [size,Nat.add_assoc] using step b ⟨x+d,hx⟩
        · simpa [size,Nat.add_assoc] using step (rev b) ⟨y+d,hy⟩
        · simpa [localC,Nat.add_assoc] using h1
        · simpa [localC,Nat.add_assoc] using h2
      · exact yes
    choose pat ok using localP
    have number : Fintype.card (Pattern c r n) < Fintype.card (Fin K) := by
      simp [Pattern,K]; ring_nf; omega
    obtain ⟨b,b',ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt pat number
    obtain ⟨lo,hi,lt,eq⟩ : ∃ lo hi : Fin K, lo < hi ∧ pat lo = pat hi := by
      rcases lt_or_gt_of_ne ne with hh|hh
      · exact ⟨b,b',hh,same⟩
      · exact ⟨b',b,hh,same.symm⟩
    generalize hpat : pat lo = pat₀
    obtain ⟨x,y,d,col,v⟩ := pat₀
    have old := ok lo; rw [hpat] at old; have other := ok hi; rw [← eq,hpat] at other
    obtain ⟨inj,center,arms⟩ := old; obtain ⟨_,center',arms'⟩ := other
    let D := (hi.val-lo.val)*n
    have positive : 0 < D := Nat.mul_pos (Nat.sub_pos_of_lt lt) (side_pos ..)
    have dx : lo.val*n+D = hi.val*n := by dsimp [D]; rw [← Nat.add_mul,Nat.add_sub_of_le lt.le]
    have indices : (rev hi).val + (hi.val-lo.val) = (rev lo).val := by
      dsimp [rev]; have := hi.isLt; change lo.val < hi.val at lt; omega
    have dy : (rev hi).val*n+D = (rev lo).val*n := by dsimp [D]; rw [← Nat.add_mul,indices]
    let X : Fin (K*n) := ⟨lo.val*n+x.val,step lo x⟩
    let Y : Fin (K*n) := ⟨(rev hi).val*n+y.val,step (rev hi) y⟩
    have xx (a : ℕ) : X.val+(D+a) = hi.val*n+(x.val+a) := by dsimp [X]; omega
    have yy (a : ℕ) : Y.val+(D+a) = (rev lo).val*n+(y.val+a) := by dsimp [Y]; omega
    have nd (u : ℕ) (hu : x.val+u < n) : D+u < K*n  := by
      have := step hi ⟨x.val+u,hu⟩; rw [← xx] at this; omega
    let delta : Fin (r+1) → Fin (K*n) := Fin.cons ⟨D,by simpa using nd 0 (by simp)⟩
      (fun i => ⟨D+(d i).val,nd _ (arms i).2.1⟩)
    have fresh (i) : v ≠ col i := by
      intro hv; apply h
      refine ⟨lo.val*n+x.val,(rev lo).val*n+y.val,(d i).val,(arms i).1,?_,?_,?_,?_⟩
      · simpa [size,Nat.add_assoc] using step lo ⟨_,(arms i).2.1⟩
      · simpa [size,Nat.add_assoc] using step (rev lo) ⟨_,(arms i).2.2.1⟩
      · simpa [localC,Nat.add_assoc] using center.trans (hv.trans (arms i).2.2.2.1.symm)
      · simpa [localC,Nat.add_assoc] using center.trans (hv.trans (arms i).2.2.2.2.symm)
    refine Or.inr ⟨(X,Y,delta,Fin.cons v col,z X Y),?_,rfl,?_⟩
    · intro i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [fresh]
      · simp [Ne.symm (fresh i)]
      · simp [inj.eq_iff]
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simp only [delta,Fin.cons_zero]; have ex := xx 0; have ey := yy 0
        simp only [Nat.add_zero] at ex ey; rw [ex,ey]
        exact ⟨positive,step hi x,step (rev lo) y,center',center⟩
      · simp only [delta,Fin.cons_succ,xx,yy]; exact ⟨by omega,step hi ⟨_,(arms i).2.1⟩,
          step (rev lo) ⟨_,(arms i).2.2.1⟩,(arms' i).2.2.2.1,(arms i).2.2.2.2⟩

/-- **A finite color bound for the exact-sum corner obstruction.** Use $c>0$ colors on a
square grid with coordinates starting at zero. Set $N_0=1$ and
$N_{r+1}=N_r(1+N_r^{r+2}c^{r+1})$. If the side length is at least $N_{c+1}$, then three
points of one color form an axis-aligned corner in the grid: starting from the vertex, move
a common positive distance right or up to obtain the other two points.
In particular a grid coloring that avoids such corners, as needed for the three-party
exact-sum problem, cannot use only $c$ colors at that side length.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Theorem 4.7, pp. 58–59 (states
$C_n\ge\Omega(\log\log n/\log\log\log n)$, by a rainbow-corner induction for more than three
colors). The explicit recurrence, the threshold $N_{c+1}$ and the cases $c\le 3$ are proved here. -/
theorem corner_free_grid_colors {c N : ℕ} (z : Fin N → Fin N → Fin c)
    (large : (Nat.rec 1 (fun r n => (1 + n * n * n ^ r * c ^ r * c) * n) (c + 1)) ≤ N) :
    ∃ x y d : ℕ, 0 < d ∧ ∃ (hx : x+d < N) (hy : y+d < N),
      z ⟨x,by omega⟩ ⟨y,by omega⟩ = z ⟨x+d,hx⟩ ⟨y,by omega⟩ ∧
      z ⟨x,by omega⟩ ⟨y,by omega⟩ = z ⟨x,by omega⟩ ⟨y+d,hy⟩ := by
  classical
  have eq (r) : side c r = Nat.rec 1 (fun a n => (1+n*n*n^a*c^a*c)*n) r := by
    induction r <;> simp_all [side]
  have npos : 0 < N := (side_pos c (c+1)).trans_le ((eq _).trans_le large)
  let idx (x : ℕ) : Fin N := if h : x < N then ⟨x,h⟩ else ⟨0,npos⟩
  rcases fan_or_corner c (c+1) (fun x y => z (idx x) (idx y)) with ⟨x,y,d,hd,hx,hy,h1,h2⟩|⟨p,hp⟩
  · have xn := hx.trans_le ((eq _).trans_le large); have yn := hy.trans_le ((eq _).trans_le large)
    exact ⟨x,y,d,hd,xn,yn,by simpa [idx, xn,yn,show x<N by omega,show y<N by omega] using h1,
      by simpa [idx,xn,yn,show x<N by omega,show y<N by omega] using h2⟩
  · obtain ⟨x,y,d,col,v⟩ := p
    have le := Fintype.card_le_of_injective col hp.1; simp at le

end MathlibExt.Computability.CommunicationComplexity
