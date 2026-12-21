/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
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

section Streak
open Finset

/-- The weight of one bit of bias $p$: $p$ for `true` and $1-p$ for `false`. -/
def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- **Disagreement-streak probability.** For a bias $p$, a delay $d$ and a horizon $n$, the
probability that a stream of $n+d$ independent bits, each `true` with probability $p$, has bit
$k+d$ different from bit $k$ for every $k<n$: the sum, over the strings with this property, of
the product of the bit weights. -/
noncomputable def streakProb (p : ℝ) (d n : ℕ) : ℝ :=
  ∑ x : Fin (n + d) → Bool,
    if ∀ k : Fin n, x ⟨k + d, by have := k.isLt; omega⟩ ≠ x ⟨k, by have := k.isLt; omega⟩ then
      ∏ i, bitWeight p (x i)
    else 0

/- The bit at position `i` of the alternating string with first bits `y`. -/
private def chainBit {d : ℕ} (pd : 0 < d) (y : Fin d → Bool) (i : ℕ) : Bool :=
  y ⟨i % d, Nat.mod_lt _ pd⟩ != decide (i / d % 2 = 1)

private theorem chainBit_lt {d : ℕ} (pd : 0 < d) (y : Fin d → Bool) {i : ℕ} (h : i < d) :
    chainBit pd y i = y ⟨i, h⟩ := by
  simp [chainBit, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

private theorem chainBit_add {d : ℕ} (pd : 0 < d) (y : Fin d → Bool) (k : ℕ) :
    chainBit pd y (k + d) = !chainBit pd y k := by
  have h1 : (⟨(k + d) % d, Nat.mod_lt _ pd⟩ : Fin d) = ⟨k % d, Nat.mod_lt _ pd⟩ :=
    Fin.ext (Nat.add_mod_right k d)
  have h3 : decide ((k + d) / d % 2 = 1) = !decide (k / d % 2 = 1) := by
    rw [Nat.add_div_right k pd]
    by_cases h : k / d % 2 = 1 <;> simp [h] <;> omega
  unfold chainBit
  rw [h1, h3]
  cases y ⟨k % d, Nat.mod_lt _ pd⟩ <;> cases decide (k / d % 2 = 1) <;> rfl

private theorem streakProb_eq {p : ℝ} {d : ℕ} (pd : 0 < d) (n : ℕ) :
    streakProb p d n =
      ∑ y : Fin d → Bool, ∏ i ∈ range (n + d), bitWeight p (chainBit pd y i) := by
  classical
  unfold streakProb
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun y i => chainBit pd y i)
    (fun x r => x ⟨r, by have := r.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro y _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k
    rw [chainBit_add]
    cases chainBit pd y k <;> simp
  · intro x _; simp
  · intro y _; funext r; exact chainBit_lt pd y r.isLt
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext i
    have key : ∀ m (hm : m < n + d),
        chainBit pd (fun r : Fin d => x ⟨r, by have := r.isLt; omega⟩) m = x ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        rcases lt_or_ge m d with h | h
        · rw [chainBit_lt pd _ h]
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + d := ⟨m - d, by omega⟩
          rw [chainBit_add, ih k (by omega) (by omega)]
          have hk := hx ⟨k, by omega⟩
          revert hk
          cases x ⟨k, by omega⟩ <;> cases x ⟨k + d, hm⟩ <;> simp
    exact key i i.isLt
  · intro y _
    exact (Fin.prod_univ_eq_prod_range (fun i => bitWeight p (chainBit pd y i)) (n + d)).symm

private theorem sum_prod_chain {p : ℝ} {d : ℕ} (pd : 0 < d) (N : ℕ) :
    ∑ y : Fin d → Bool, ∏ i ∈ range N, bitWeight p (chainBit pd y i) =
      ∏ r : Fin d, ∑ b : Bool, ∏ i ∈ (range N).filter (fun i => i % d = r.val),
        bitWeight p (b != decide (i / d % 2 = 1)) := by
  classical
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.prod_fiberwise_of_maps_to (t := (univ : Finset (Fin d)))
    (g := fun i => (⟨i % d, Nat.mod_lt _ pd⟩ : Fin d)) (fun _ _ => mem_univ _)]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  have hf : ((range N).filter fun i => (⟨i % d, Nat.mod_lt _ pd⟩ : Fin d) = r) =
      (range N).filter (fun i => i % d = r.val) := by
    ext i; simp [Fin.ext_iff]
  rw [hf]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  simp only [Finset.mem_filter] at hi
  unfold chainBit
  rw [show (⟨i % d, Nat.mod_lt _ pd⟩ : Fin d) = r from Fin.ext hi.2]

private theorem chain_mem {d n r t : ℕ} (pd : 0 < d) (hr : r < d) :
    t < n / d + (if r < n % d then 1 else 0) + 1 ↔ r + d * t < n + d := by
  have e := Nat.div_add_mod n d
  have hs := Nat.mod_lt n pd
  generalize n / d = q at *
  generalize n % d = s at *
  constructor
  · intro ht
    have h1 : t ≤ q + (if r < s then 1 else 0) := by omega
    have h2 := Nat.mul_le_mul_left d h1
    split_ifs at h2 with h <;> (simp only [mul_add, mul_one, add_zero] at h2; omega)
  · intro h
    by_contra hc
    have h1 : q + (if r < s then 1 else 0) + 1 ≤ t := by omega
    have h2 := Nat.mul_le_mul_left d h1
    split_ifs at h2 with h' <;> (simp only [mul_add, mul_one, add_zero] at h2; omega)

private theorem chain_prod {d n r : ℕ} (pd : 0 < d) (hr : r < d) (G : ℕ → ℝ) :
    ∏ i ∈ (range (n + d)).filter (fun i => i % d = r), G (i / d) =
      ∏ t ∈ range (n / d + (if r < n % d then 1 else 0) + 1), G t := by
  refine Finset.prod_nbij' (fun i => i / d) (fun t => r + d * t) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have e := Nat.mod_add_div i d
    rw [hi.2] at e
    rw [chain_mem pd hr]; omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    refine ⟨(chain_mem pd hr).1 ht, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    have e := Nat.mod_add_div i d
    rw [hi.2] at e; exact e
  · intro t _
    rw [Nat.add_mul_div_left _ _ pd, Nat.div_eq_of_lt hr, zero_add]
  · intro i _; rfl

private theorem chain_sq (p : ℝ) (j : ℕ) :
    (∑ b : Bool, ∏ t ∈ range (j + 1), bitWeight p (b != decide (t % 2 = 1))) ^ 2 =
      (p * (1 - p)) ^ j * (4 * (p * (1 - p))) ^ (j % 2) := by
  have step : ∀ b k, ∏ t ∈ range (2 * k), bitWeight p (b != decide (t % 2 = 1)) =
      (p * (1 - p)) ^ k := by
    intro b k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        decide_eq_false (show ¬(2 * k % 2 = 1) by omega),
        decide_eq_true (show (2 * k + 1) % 2 = 1 by omega)]
      cases b <;> simp [bitWeight] <;> ring
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [show 2 * k % 2 = 0 by omega, pow_zero, mul_one, Fintype.sum_bool, prod_range_succ,
      prod_range_succ, step, step, decide_eq_false (show ¬(2 * k % 2 = 1) by omega)]
    simp [bitWeight]; ring
  · rw [show (2 * k + 1) % 2 = 1 by omega, pow_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      Fintype.sum_bool, step, step]
    ring

private theorem sum_chain_len {d n : ℕ} (pd : 0 < d) :
    ∑ r ∈ range d, (n / d + if r < n % d then 1 else 0) = n := by
  have e := Nat.div_add_mod n d
  have hs := Nat.mod_lt n pd
  generalize n / d = q at *
  generalize n % d = s at *
  obtain ⟨u, rfl⟩ : ∃ u, d = s + u := ⟨d - s, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ range s, (q + if x < s then 1 else 0) = ∑ x ∈ range s, (q + 1) :=
    Finset.sum_congr rfl (fun x hx => by simp [Finset.mem_range.1 hx])
  have h2 : ∑ x ∈ range u, (q + if s + x < s then 1 else 0) = ∑ x ∈ range u, q :=
    Finset.sum_congr rfl (fun x _ => by simp)
  rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← e]; ring

private theorem sum_chain_odd {d n : ℕ} (pd : 0 < d) :
    ∑ r ∈ range d, (n / d + if r < n % d then 1 else 0) % 2 =
      if n / d % 2 = 0 then n % d else d - n % d := by
  have hs := Nat.mod_lt n pd
  generalize n / d = q at *
  generalize n % d = s at *
  obtain ⟨u, rfl⟩ : ∃ u, d = s + u := ⟨d - s, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ range s, (q + if x < s then 1 else 0) % 2 = ∑ x ∈ range s, (q + 1) % 2 :=
    Finset.sum_congr rfl (fun x hx => by simp [Finset.mem_range.1 hx])
  have h2 : ∑ x ∈ range u, (q + if s + x < s then 1 else 0) % 2 = ∑ x ∈ range u, q % 2 :=
    Finset.sum_congr rfl (fun x _ => by simp)
  rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · simp [h, show (q + 1) % 2 = 1 by omega]
  · simp [h, show (q + 1) % 2 = 0 by omega]

/-- **The square of the streak probability is the streak statistic.** For every bias $p$, delay
$d>0$ and horizon $n$, with $v=p(1-p)$ and $w_d(n)$ the distance from $n$ to the nearest multiple
of $2d$, the square of `streakProb p d n` equals $v^n(4v)^{w_d(n)}$. The comparisons form chains
modulo $d$; a chain of $j$ edges has probability $v^{j/2}$ if $j$ is even and $2v^{(j+1)/2}$ if
$j$ is odd, and the number of odd chains is $w_d(n)$.

Source: proved here. -/
theorem streakProb_sq (p : ℝ) {d : ℕ} (pd : 0 < d) (n : ℕ) :
    streakProb p d n ^ 2 =
      (p * (1 - p)) ^ n * (4 * (p * (1 - p))) ^ min (n % (2 * d)) (2 * d - n % (2 * d)) := by
  rw [streakProb_eq pd, sum_prod_chain pd, ← Finset.prod_pow]
  have hfac : ∀ r : Fin d,
      (∑ b : Bool, ∏ i ∈ (range (n + d)).filter (fun i => i % d = r.val),
        bitWeight p (b != decide (i / d % 2 = 1))) ^ 2 =
      (p * (1 - p)) ^ (n / d + (if r.val < n % d then 1 else 0)) *
        (4 * (p * (1 - p))) ^ ((n / d + (if r.val < n % d then 1 else 0)) % 2) := by
    intro r
    have h := fun b : Bool =>
      chain_prod (n := n) pd r.isLt (fun t => bitWeight p (b != decide (t % 2 = 1)))
    simp only [h]
    exact chain_sq p _
  rw [Finset.prod_congr rfl (fun r _ => hfac r), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun r => n / d + if r < n % d then 1 else 0),
    Fin.sum_univ_eq_sum_range (fun r => (n / d + if r < n % d then 1 else 0) % 2),
    sum_chain_len pd, sum_chain_odd pd, odd_lag_chain_count n d pd]

/-- **Streak probabilities are nonnegative.** For $0\le p\le1$, `streakProb p d n` is at least
zero.

Source: proved here. -/
theorem streakProb_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (d n : ℕ) : 0 ≤ streakProb p d n := by
  unfold streakProb
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => by unfold bitWeight; split_ifs <;> linarith
  · exact le_rfl

end Streak

/-- **Delay divisibility orders the streak statistic, with a sharp first reversal off the lattice.**
Let $0<v<1/4$, and for a delay $d>0$ and a horizon $n$ let $w_d(n)$ be the distance from $n$ to
the nearest multiple of $2d$ and $\mathrm{run}_d(n)=v^n(4v)^{w_d(n)}$. Then
$\mathrm{run}_b(n)\le\mathrm{run}_a(n)$ for every $n$ exactly when $a$ divides $b$. For $a<b$
the two agree up to $n=a$ and the first strict advantage for $a$ occurs at $n=a+1$. If $a$ does
not divide $b$, then $\mathrm{run}_b\le\mathrm{run}_a$ up to $n=2b-(b\bmod a)$, and the first
strict advantage for $b$ is at $n=2b-(b\bmod a)+1$.

With $v=p(1-p)$, `streakProb_sq` proves that $\mathrm{run}_d(n)$ is the square of
`streakProb p d n`, the probability that, in an iid stream of $p$-biased bits, $n$ consecutive
bits all disagree with the bits $d$ positions earlier. `streakProb_le_iff_dvd` states the
divisibility order for these probabilities. The test counts actual biased bit strings at two
different lags.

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

/-- **Delay divisibility orders the streak probabilities.** For a bias $0<p<1$ with $p\ne1/2$
and delays $a,b>0$, `streakProb p b n ≤ streakProb p a n` holds for every horizon $n$ exactly
when $a$ divides $b$.

Source: proved here from `lag_streak_first_reversal` and `streakProb_sq`. -/
theorem streakProb_le_iff_dvd {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hp : p ≠ 1 / 2) {a b : ℕ}
    (pa : 0 < a) (pb : 0 < b) : (∀ n, streakProb p b n ≤ streakProb p a n) ↔ a ∣ b := by
  have pv : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have cap : p * (1 - p) < 1 / 4 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
    nlinarith
  have key := (lag_streak_first_reversal a b pa pb _ pv cap).1
  simp only at key
  rw [← key]
  refine forall_congr' fun n => ?_
  rw [← sq_le_sq₀ (streakProb_nonneg h0.le h1.le b n) (streakProb_nonneg h0.le h1.le a n),
    streakProb_sq p pb, streakProb_sq p pa]

end MathlibExt.Probability
