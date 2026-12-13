/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A two-mode retry plan can always extend an optimal deadline prefix only under crossed odds.**
Two channel classes persist across retries. In class zero modes A and B fail with chances
$a<b$; in class one they fail with chances $c>d$, all four strictly between zero and one.
Retries are conditionally independent. With positive class masses $u,v$, the failure bill
after $i$ uses of A and $j$ of B is $F(i,j)=ua^ib^j+vc^id^j$. For every choice of masses
and every deadline-optimal pair of counts, at least one single retry extends it to an optimum
at the next deadline exactly when $b\ge d$ and $a\le c$. If either comparison fails, the
one- and two-retry optima can already be incompatible.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.30, p. 468, poses a packet retransmission problem.
Proved here: the extension criterion for retry modes coupled through a persistent channel class.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem universal_retry_prefix_criterion (a b c d : ℝ)
    (bounds : 0 < a ∧ b < 1 ∧ 0 < d ∧ c < 1)
    (ab : a < b) (dc : d < c) :
    let F := fun u v : ℝ => fun i j : ℕ => u*a^i*b^j+v*c^i*d^j
    let best := fun (f : ℕ → ℕ → ℝ) i j => ∀ k l,k+l=i+j → f i j≤f k l
    (∀ u>0,∀ v>0,∀ i j,best (F u v) i j → best (F u v) (i+1) j ∨ best (F u v) i (j+1)) ↔
      d≤b ∧ a≤c := by
  intro F best; have ap := bounds.1; have dp := bounds.2.2.1
  have deny (a b c d : ℝ) (ap : 0<a) (ab : a<b) (bd : b<d) (dc : d<c) :
      ∃ u>0,∃ v>0,u*a+v*c<u*b+v*d ∧ u*b^2+v*d^2<u*a*b+v*c*d ∧
        u*b^2+v*d^2<u*a^2+v*c^2 := by
    let u := (c-d)*(b+d); let v := 2*b*(b-a); have bp := ap.trans ab; have dp := bp.trans bd
    have up : 0<u := mul_pos (sub_pos.mpr dc) (add_pos bp dp)
    have vp : 0<v := mul_pos (by positivity) (sub_pos.mpr ab)
    have z := mul_pos (mul_pos (sub_pos.mpr dc) (sub_pos.mpr ab)) (sub_pos.mpr bd)
    have one : u*a+v*c<u*b+v*d := by dsimp only [u,v]; linarith only [z]
    have two : u*b^2+v*d^2<u*a*b+v*c*d := by dsimp only [u,v]; nlinarith only [mul_pos bp z]
    have h : 0<v*(c-d)*d-u*(b-a)*b := by linarith only [two]
    have v₁ := mul_pos (mul_pos vp (sub_pos.mpr dc)) (sub_pos.mpr dc)
    have v₂ := mul_pos (mul_pos up (sub_pos.mpr ab)) (sub_pos.mpr ab)
    exact ⟨u,up,v,vp,one,two,by linarith only [two,h,v₁,v₂]⟩
  constructor
  · intro ex; constructor
    · by_contra! bd; obtain ⟨u,up,v,vp,one,two,three⟩ := deny a b c d ap ab bd dc
      have first : best (F u v) 1 0 := by
        intro k l eq; have : k=0 ∧ l=1 ∨ k=1 ∧ l=0 := by omega
        rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [F,one.le]
      rcases ex u up v vp 1 0 first with h|h <;> have bad := h 0 2 (by decide) <;>
        simp [F] at bad <;> linarith only [bad,two,three]
    · by_contra! ca; obtain ⟨v,vp,u,up,one,two,three⟩ := deny d c b a dp dc ca ab
      have first : best (F u v) 0 1 := by
        intro k l eq; have : k=0 ∧ l=1 ∨ k=1 ∧ l=0 := by omega
        rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [F]; linarith only [one]
      rcases ex u up v vp 0 1 first with h|h <;> have bad := h 2 0 (by decide) <;>
        simp [F] at bad <;> linarith only [bad,two,three]
  · rintro ⟨db,ac⟩ u up v vp i j old
    have move (A B : ℝ) (a₀ : 0<A) (le : A≤B) (k l m n : ℕ) (kn : k≤m) (size : k+l=m+n) :
        A^m*B^n≤A^k*B^l := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le kn
      have eq : l=n+z := by omega
      rw [eq,pow_add,pow_add]; have p := pow_le_pow_left₀ a₀.le le z
      nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg a₀.le k) (pow_nonneg (a₀.le.trans le) n))
        (sub_nonneg.mpr p)]
    have side k l (e : k+l=i+j+1) : F u v i (j+1)≤F u v k l ∨ F u v (i+1) j≤F u v k l := by
      by_cases ki : k ≤ i
      · left; obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l≠0)
        have size : k+l=i+j := by omega
        have h := old k l size; have less := move a b ap ab.le k l i j ki size
        dsimp only [F] at h ⊢; simp only [pow_succ]
        nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr h),
          mul_nonneg (mul_nonneg up.le (sub_nonneg.mpr db)) (sub_nonneg.mpr less)]
      · right; obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
        have size : k+l=i+j := by omega
        have h := old k l size; have less := move d c dp dc.le l k j i (by omega) (by omega)
        dsimp only [F] at h ⊢; simp only [pow_succ]
        nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr h),
          mul_nonneg (mul_nonneg vp.le (sub_nonneg.mpr ac)) (sub_nonneg.mpr less)]
    rcases le_total (F u v (i+1) j) (F u v i (j+1)) with h|h
    · left; intro k l e; exact (side k l (by omega)).elim (fun q => h.trans q) id
    · right; intro k l e; exact (side k l (by omega)).elim id (fun q => h.trans q)

end InformationTheory
