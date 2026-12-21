/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private theorem odd_lag_chain_count (n d : ℕ) (pd : 0 < d) :
    (if n/d%2=0 then n%d else d-n%d)=min (n%(2*d)) (2*d-n%(2*d)) := by
  let l := n/d; let r := n%d
  have total : d*l+r=n := Nat.div_add_mod _ _
  have split := Nat.div_add_mod l 2
  have size : r<d := Nat.mod_lt _ pd
  have odd : l%2<2 := Nat.mod_lt _ (by decide)
  have eq : n=2*d*(l/2)+(r+d*(l%2)) := by
    calc n=d*l+r := total.symm
         _=d*(2*(l/2)+l%2)+r := by rw [split]
         _=_ := by ring
  have form : n%(2*d)=r+d*(l%2) := by
    have rem : r+d*(l%2)<2*d := by
      rcases (show l%2=0 ∨ l%2=1 by omega) with z|z <;> rw [z] <;> simp <;> omega
    conv_lhs => rw [eq,Nat.add_mod]
    simp [Nat.mod_eq_of_lt rem]
  rw [form]; change (if l%2=0 then r else d-r)=_
  rcases (show l%2=0 ∨ l%2=1 by omega) with z|z <;> rw [z] <;> simp <;> omega

/-- **Delay divisibility orders the streak statistic, with a sharp first reversal off the lattice.**
Let $0<v<1/4$, and for a delay $d>0$ and a horizon $n$ let $w_d(n)$ be the distance from $n$ to
the nearest multiple of $2d$ and $\mathrm{run}_d(n)=v^n(4v)^{w_d(n)}$. Then
$\mathrm{run}_b(n)\le\mathrm{run}_a(n)$ for every $n$ exactly when $a$ divides $b$. For $a<b$
the two agree up to $n=a$ and the first strict advantage for $a$ occurs at $n=a+1$. If $a$ does
not divide $b$, then $\mathrm{run}_b\le\mathrm{run}_a$ up to $n=2b-(b\bmod a)$, and the first
strict advantage for $b$ is at $n=2b-(b\bmod a)+1$.

Read with $v=p(1-p)$ for an iid stream of $p$-biased bits, $\mathrm{run}_d(n)$ is the square of
the probability that $n$ consecutive bits all disagree with the bits $d$ positions earlier (the
comparisons form chains modulo $d$, and a chain of $j$ edges contributes $v^j$, times $4v$ if
$j$ is odd); the theorem proves the stated order for $\mathrm{run}$, not this identity. The test
counts actual biased bit strings at two different lags.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The delay order and earliest reversal for disagreement streaks are derived here. -/
theorem lag_streak_first_reversal (a b : ℕ) (pa : 0 < a) (pb : 0 < b)
    (v : ℝ) (pv : 0 < v) (cap : v < 1 / 4) :
    let w := fun d n : ℕ => min (n%(2*d)) (2*d-n%(2*d))
    let run := fun d (n : ℕ) => v^n*(4*v)^(w d n)
    ((∀ n,run b n≤run a n) ↔ a∣b) ∧ (a<b →
      (∀ n≤a,run a n=run b n) ∧ run b (a+1)<run a (a+1) ∧
      (¬a∣b → let last := 2*b-b%a
        (∀ n≤last,run b n≤run a n) ∧ run a (last+1)<run b (last+1))) := by
  intro w run; have p4 : 0<4*v := by positivity
  have l4 : 4*v<1 := by linarith only [cap]
  have less d D n : run d n<run D n ↔ w D n<w d n := by
    dsimp only [run]; rw [mul_lt_mul_iff_right₀ (pow_pos pv n)]
    exact (pow_right_strictAnti₀ p4 l4).lt_iff_gt
  have le d D n : run d n≤run D n ↔ w D n≤w d n := by rw [←not_lt,less,not_lt]
  have first d (pd : 0<d) n (h : n≤d) : w d n=n := by
    dsimp only [w]; rw [Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]
  have second d (pd : 0<d) n (l : d≤n) (h : n≤2*d) : w d n=2*d-n := by
    dsimp only [w]; rcases h.eq_or_lt with rfl|lt; · simp
    rw [Nat.mod_eq_of_lt lt,min_eq_right (by omega)]
  have per d i n : w d (2*d*i+n)=w d n := by simp [w,Nat.add_mod]
  have unitStep d (pd : 0<d) n : w d n≤w d (n+1)+1 ∧ w d (n+1)≤w d n+1 := by
    have decomp : n=2*d*(n/(2*d))+n%(2*d) := (Nat.div_add_mod _ _).symm
    have sub : w d n=w d (n%(2*d)) := by dsimp only [w]; rw [Nat.mod_mod]
    have next : w d (n+1)=w d (n%(2*d)+1) := by
      conv_lhs => rw [decomp,add_assoc,per]
    rw [sub,next]; have lo := Nat.mod_lt n (by omega : 0<2*d)
    rcases lt_or_ge (n%(2*d)) d with h|h
    · rw [first d pd _ (by omega),first d pd _ (by omega)]; omega
    · rw [second d pd _ h lo.le,second d pd _ (by omega) (by omega)]; omega
  have lim d (pd : 0<d) i j (ij : i≤j) : w d i≤w d j+(j-i) := by
    induction j,ij using Nat.le_induction with
    | base => simp
    | succ j h ih => have z := (unitStep d pd j).1; omega
  have zero d j : w d (2*d*j)=0 := by simp [w]
  constructor
  · constructor
    · intro h; have e := (le _ _ _).mp (h (2*b)); have z := zero b 1; rw [mul_one] at z
      rw [z] at e; have l : 2*b%(2*a)<2*a := Nat.mod_lt _ (by omega)
      change min (2*b%(2*a)) (2*a-2*b%(2*a))≤0 at e
      have div := Nat.dvd_of_mod_eq_zero (show 2*b%(2*a)=0 by omega)
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp div
    · rintro ⟨t,rfl⟩ n; apply (le _ _ _).mpr
      let m := 2*(a*t); let r := n%m; let q := n/m
      have pn : 0<m := by dsimp only [m]; omega
      have decomp : n=m*q+r := (Nat.div_add_mod _ _).symm
      have prod : m*q=2*a*(t*q) := by dsimp only [m]; ring
      have e : w a n=w a r := by conv_lhs => rw [decomp,prod,per]
      rw [e]; change w a r≤min r (m-r)
      apply le_min ((min_le_left _ _).trans (Nat.mod_le r _))
      have rz : w a m=0 := by dsimp only [m]; rw [←mul_assoc,zero]
      have z := lim a pa r m (Nat.mod_lt n pn).le; simpa only [rz,zero_add] using z
  · intro ab; refine ⟨?_,?_,?_⟩
    · intro n h; dsimp only [run]; rw [first a pa _ h,first b pb _ (h.trans ab.le)]
    · apply (less _ _ _).mpr
      rw [first b pb _ (by omega),second a pa _ (by omega) (by omega)]; omega
    · intro nd last; let r := b%a; let q := b/a; let L := 2*(a*q)
      have decomp : a*q+r=b := Nat.div_add_mod _ _
      have lt : r<a := Nat.mod_lt _ pa; have pr : 0<r := by
        by_contra! z; exact nd (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero z))
      have endp : last=L+r := by change 2*b-r=2*(a*q)+r; omega
      have lastb : last<2*b := by dsimp only [last,r] at *; omega
      have L0 := zero a q; have eqL : w a L=0 := by dsimp only [L]; rw [←mul_assoc]; exact L0
      constructor
      · intro n hn; apply (le _ _ _).mpr
        rcases le_or_gt n b with l|l
        · rw [first b pb _ l]; exact (min_le_left _ _).trans (Nat.mod_le _ _)
        rw [second b pb _ l.le (by omega)]
        rcases le_or_gt n L with u|u; · have z := lim a pa n L u; omega
        have dec : n=L+(n-L) := by omega
        have X : w a n=w a (n-L) := by
          calc w a n = w a (L+(n-L)) := congrArg (w a) dec
               _ = _ := by change w a (2*(a*q)+(n-L))=_; rw [←mul_assoc 2 a q,per]
        have B : w a (n-L)≤n-L := (min_le_left _ _).trans (Nat.mod_le (n-L) (2*a))
        rw [X]; omega
      · apply (less _ _ _).mpr; rw [second b pb _ (by dsimp only [last]; omega) (by omega)]
        rw [endp,add_assoc]; change _<w a (2*(a*q)+(r+1))
        rw [←mul_assoc 2 a q,per,first a pa _ (by omega)]
        dsimp only [L] at *; omega

end MathlibExt.Probability
