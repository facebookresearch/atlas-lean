/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A horizon-dependent release from a switching charge -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForecastHorizonUnlock

/-- **Return at a review, including the value of the realized forecast state.** For reals
$a,b,c,d,U,V,z$ and flags for the previous forecast and the label (true stands for A), the
value is $r-s+d(zU+(1-z)V)$, where $r=az$ for label A and $r=b(1-z)$ for label B, and
$s=c(1-z)$ after a previous A and $s=cz$ after a previous B. When $0\le z\le1$, this is the
forecaster's expected return against that label when it forecasts A with probability $z$:
correct A and B forecasts pay $a$ and $b$, errors pay nothing, changing the forecast costs $c$,
and the next values $U$ (after A) and $V$ (after B) are discounted by $d$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, evaluates continuation play
before an earlier choice. The switching costs and forecast rewards are specified here. -/
def payout (a b c d U V : ℝ) (old label : Bool) (z : ℝ) :=
  (if label then a * z else b * (1 - z)) - (if old then c * (1 - z) else c * z)+
    d * (z * U + (1 - z) * V)

private def tent (a b s z : ℝ) := s * z + min (a * z) (b * (1 - z))

private theorem ridge {a b p s : ℝ} (ap : 0 < a) (bp : 0 < b) (pp : 0 < p)
    (meet : p * (a + b) = b) (down : s < b) (z : ℝ) (nn : 0 ≤ z) :
    tent a b s z≤max 0 (p * (a + s)) ∧ (tent a b s z=max 0 (p * (a + s)) ↔
      (a + s<0 ∧ z=0) ∨ (a + s=0 ∧ z≤p) ∨ (0<a + s ∧ z=p)) := by
  have den := add_pos ap bp; have flat : a * p=b * (1 - p) := by nlinarith only [meet]
  have left (h : z≤p) : tent a b s z=(a + s) * z := by
    have q := mul_le_mul_of_nonneg_right h den.le
    dsimp [tent]; rw [min_eq_left (by nlinarith only [q, meet])]; ring
  by_cases lp : z≤p
  · rw [left lp]; rcases lt_trichotomy (a + s) 0 with neg|eq|pos
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos pp.le neg.le)]
      simp only [neg, neg.ne, not_lt.mpr neg.le, true_and, false_and, or_false]
      exact ⟨mul_nonpos_of_nonpos_of_nonneg neg.le nn, mul_eq_zero.trans (or_iff_right neg.ne)⟩
    · simp [eq, lp]
    · rw [max_eq_right (mul_nonneg pp.le pos.le), mul_comm p]
      simp only [not_lt.mpr pos.le, pos.ne', pos, false_and, true_and, false_or]
      exact ⟨mul_le_mul_of_nonneg_left lp pos.le, mul_right_inj' pos.ne'⟩
  · have zp := lt_of_not_ge lp; have q := mul_lt_mul_of_pos_right zp den
    have ord : b * (1 - z)<a * z := by nlinarith only [q, meet]
    have strict : tent a b s z<p * (a + s) := by
      dsimp [tent]; rw [min_eq_right ord.le]
      nlinarith only [flat, mul_pos (sub_pos.mpr zp) (sub_pos.mpr down)]
    have lt := strict.trans_le (le_max_right 0 _)
    simp [lt.le, lt.ne, lp, zp.ne', (pp.trans zp).ne']

private theorem geometric (k eta D : ℝ) (kp : 0 < k) (ep : 0 < eta) (eu : eta < 1)
    (dp : 0 < D) : let K := k / (1 - eta); let M := fun n : ℕ => min D (K * (1 - eta ^ n))
    M 0=0 ∧ (∀ n, 0≤M n ∧ M n≤K) ∧ ∀ n, M (n + 1)=min D (k + eta * M n) := by
  intro K M; have den := sub_pos.mpr eu; have Kp : 0<K := div_pos kp den
  have id : K * (1 - eta)=k := div_mul_cancel₀ _ den.ne'
  have step n : K * (1 - eta ^ (n + 1))=k + eta * (K * (1 - eta ^ n)) := by
    rw [pow_succ]; nlinarith only [id]
  have bounds n : 0≤K * (1 - eta ^ n) ∧ K * (1 - eta ^ n)≤K := by
    have lo := pow_nonneg ep.le n; have hi := pow_le_one₀ (n := n) ep.le eu.le
    exact ⟨mul_nonneg Kp.le (sub_nonneg.mpr hi), by nlinarith only [mul_nonneg Kp.le lo]⟩
  refine ⟨by simp [M, dp.le],
    fun n => ⟨le_min dp.le (bounds n).1, (min_le_right ..).trans (bounds n).2⟩, ?_⟩
  intro n; dsimp only [M]; rw [step]; by_cases low : K * (1 - eta ^ n)≤D
  · rw [min_eq_right low]
  · have DK := (le_of_not_ge low).trans (bounds n).2
    have sat : D≤k + eta * D := by nlinarith only [id, mul_le_mul_of_nonneg_right DK den.le]
    have cmp := mul_le_mul_of_nonneg_left (le_of_not_ge low) ep.le
    rw [min_eq_left (le_of_not_ge low), min_eq_left sat, min_eq_left (by linarith only [sat, cmp])]

/-- **An irreversible last-review forecast can become mixed with enough reviews left.**
Suppose $0<a<c<b$ and $0<d<1$, with $a,b$ the rewards, $c$ the switching fee and $d$ the
discount of `payout`. Put $p=b/(a+b)$, $k=(1-p)(b-c)$, $h=dp$
and $D=(2p-1)c$. With $n$ reviews left, the difference of security values from
previous A rather than B is $G_n=\min(D,k(1-h^n)/(1-h))$. At a review with $n$
further reviews, the only optimal A probability from previous A is $p$. From
previous B it is zero below the threshold $dG_n=c-a$, any number in $[0,p]$
at equality, and $p$ above. Some finite horizon makes holding B strictly suboptimal
exactly when $c-a<dD$. At the critical fee the threshold is never reached at a
finite horizon. Here the two-state value sequence is the unique one with zero terminal
values in which each value from previous A or B is the greatest, over $z\in[0,1]$, of the
smaller of the two `payout` values for labels A and B (the opponent minimizes the return), with
the next values as continuation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, explains backward evaluation.
The state gap, all maximizing initial mixtures and the finite unlocking test are derived here. -/
theorem reviews (a b c d : ℝ) (reward : 0 < a) (cost : a < c) (room : c < b)
    (discount : d ∈ Set.Ioo (0 : ℝ) 1) :
    let p := b / (a + b); let k := (1 - p) * (b - c); let h := d * p; let D := (2 * p - 1) * c
    let K := k / (1 - h); let G := fun n : ℕ => min D (K * (1 - h ^ n))
    let I := Set.Icc (0 : ℝ) 1
    let pay := fun (W : ℕ → ℝ × ℝ) n old z =>
      min (payout a b c d (W n).1 (W n).2 old true z) (payout a b c d (W n).1 (W n).2 old false z)
    let solves := fun W => W 0=((0 : ℝ), 0) ∧ ∀ n (old : Bool),
      IsGreatest {r | ∃ z ∈ I, r=pay W n old z} (if old then (W (n + 1)).1 else (W (n + 1)).2)
    ∃ V, solves V ∧ (∀ W, solves W → W=V) ∧ (∀ n, (V n).1 - (V n).2=G n) ∧
      (∀ n,∀ z ∈ I, (pay V n true z=(V (n + 1)).1 ↔ z=p) ∧
        (pay V n false z=(V (n + 1)).2 ↔
          (d * G n<c - a ∧ z=0) ∨ (d * G n=c - a ∧ z≤p) ∨ (c - a<d * G n ∧ z=p))) ∧
      ((∃ n, pay V n false 0<(V (n + 1)).2) ↔ c - a<d * D) ∧
      (c - a=d * D → ∀ n, d * G n<c - a) := by
  classical
  intro p k h D K G I pay solves
  have cp := reward.trans cost; have bp := cp.trans room
  have dd := discount.1; have du := discount.2
  have den := add_pos reward bp; have pp : 0<p := div_pos bp den
  have pu : p<1 := (div_lt_one den).2 (by linarith only [reward])
  have meet : p * (a + b)=b := div_mul_cancel₀ _ den.ne'
  have half : 0<2 * p - 1 := by
    apply (mul_lt_mul_iff_left₀ den).1; nlinarith only [meet, cost, room]
  have Dp : 0<D := mul_pos half cp; have kp : 0<k := mul_pos (sub_pos.mpr pu) (sub_pos.mpr room)
  have hp : 0<h := mul_pos dd pp; have hu : h<1 := by
    change d * p<1; exact (mul_lt_mul_of_pos_right du pp).trans_eq (one_mul _) |>.trans pu
  have dn := sub_pos.mpr hu; have Kp : 0<K := div_pos kp dn
  have Kunit : K * (1 - h)=k := div_mul_cancel₀ _ dn.ne'
  have parts : G 0=0 ∧ (∀ n, 0≤G n ∧ G n≤K) ∧ ∀ n, G (n + 1)=min D (k + h * G n) :=
    geometric k h D kp hp hu Dp
  have eqk : k - p * (a - c)=D := by dsimp [k, D]; nlinarith only [meet]
  have space : c + d * K<b := by
    apply (mul_lt_mul_iff_left₀ dn).1
    have id := congrArg (fun x : ℝ => d * x) Kunit; dsimp [h, k] at id ⊢
    nlinarith only [id, mul_pos (sub_pos.mpr room) (sub_pos.mpr du)]
  let V : ℕ → ℝ × ℝ := Nat.rec (0, 0) (fun n q =>
    (d * q.2 + k + h * (q.1 - q.2), d * q.2 + max 0 (p * (a - c + d * (q.1 - q.2)))))
  have gap n : (V n).1 - (V n).2=G n := by
    induction n with
    | zero => change (0 : ℝ) - 0=G 0; rw [sub_zero, parts.1]
    | succ n ih =>
      change d * (V n).2 + k + h * ((V n).1 - (V n).2)-
        (d * (V n).2 + max 0 (p * (a - c + d * ((V n).1 - (V n).2))))=G (n + 1)
      rw [ih, parts.2.2 n]; dsimp only [h]
      have q : k + d * p * G n - p * (a - c + d * G n)=D := by nlinarith only [eqk]
      by_cases pos : 0≤p * (a - c + d * G n)
      · rw [max_eq_right pos, min_eq_left (by linarith only [q, pos])]
        linarith only [q]
      · rw [max_eq_left (le_of_not_ge pos), min_eq_right (by linarith only [q, pos])]; ring
  have bounds n : c + d * G n<b := by
    have v := (parts.2.1 n).2; linarith only [space, mul_le_mul_of_nonneg_left v dd.le]
  have core n z old : pay V n old z=(if old then d * (V n).2 - c else d * (V n).2)+
      tent a b (if old then c + d * G n else d * G n - c) z := by
    rw [← gap]; dsimp [pay, payout, tent]
    cases old <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    all_goals rw [min_def, min_def]; split_ifs <;> linarith
  have up n z (iz : z ∈ I) : pay V n true z≤(V (n + 1)).1 ∧
      (pay V n true z=(V (n + 1)).1 ↔ z=p) := by
    have pos : 0<a + (c + d * G n) := by
      linarith only [reward, cp, mul_nonneg dd.le (parts.2.1 n).1]
    obtain ⟨le, crit⟩ := ridge reward bp pp meet (bounds n) z iz.1
    rw [max_eq_right (mul_nonneg pp.le pos.le)] at le crit
    have link : (V (n + 1)).1=(d * (V n).2 - c) + p * (a + (c + d * G n)) := by
      change d * (V n).2 + k + h * ((V n).1 - (V n).2)=_; rw [gap]
      dsimp [k, h]; nlinarith only [meet]
    have actual : pay V n true z=d * (V n).2 - c + tent a b (c + d * G n) z := core n z true
    rw [actual, link]; constructor
    · linarith only [le]
    · rw [add_right_inj, crit]; simp [not_lt.mpr pos.le, pos.ne', pos]
  have down n z (iz : z ∈ I) : pay V n false z≤(V (n + 1)).2 ∧
      (pay V n false z=(V (n + 1)).2 ↔
        (d * G n<c - a ∧ z=0) ∨ (d * G n=c - a ∧ z≤p) ∨ (c - a<d * G n ∧ z=p)) := by
    have below : d * G n - c<b := by linarith only [bounds n, cp]
    obtain ⟨le, crit⟩ := ridge reward bp pp meet below z iz.1
    have link : (V (n + 1)).2=d * (V n).2 + max 0 (p * (a + (d * G n - c))) := by
      change d * (V n).2 + max 0 (p * (a - c + d * ((V n).1 - (V n).2)))=_; rw [gap]; ring_nf
    have actual : pay V n false z=d * (V n).2 + tent a b (d * G n - c) z := core n z false
    rw [actual, link]; constructor
    · linarith only [le]
    · rw [add_right_inj, crit]; constructor <;> rintro (⟨l, g⟩|⟨l, g⟩|⟨l, g⟩)
      all_goals first | exact Or.inl ⟨by linarith only [l], g⟩ |
        exact Or.inr (Or.inl ⟨by linarith only [l], g⟩) |
        exact Or.inr (Or.inr ⟨by linarith only [l], g⟩)
  have pi : p ∈ I := ⟨pp.le, pu.le⟩; have zi : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have valid : solves V := by
    refine ⟨rfl, ?_⟩; intro n old; cases old
    · refine ⟨?_, ?_⟩
      · rcases lt_trichotomy (d * G n) (c - a) with l|e|g
        · exact ⟨0, zi, ((down n 0 zi).2.2 (Or.inl ⟨l, rfl⟩)).symm⟩
        · exact ⟨0, zi, ((down n 0 zi).2.2 (Or.inr (Or.inl ⟨e, pp.le⟩))).symm⟩
        · exact ⟨p, pi, ((down n p pi).2.2 (Or.inr (Or.inr ⟨g, rfl⟩))).symm⟩
      · rintro _ ⟨z, iz, rfl⟩; exact (down n z iz).1
    · refine ⟨⟨p, pi, ((up n p pi).2.2 rfl).symm⟩, ?_⟩; rintro _ ⟨z, iz, rfl⟩; exact (up n z iz).1
  have unique W (ok : solves W) : W=V := by
    funext n; induction n with
    | zero => exact ok.1
    | succ n ih =>
      have same old z : pay W n old z=pay V n old z := by dsimp [pay]; rw [ih]
      have h old := ok.2 n old; simp_rw [same] at h
      exact Prod.ext ((h true).unique (valid.2 n true)) ((h false).unique (valid.2 n false))
  have loses n : pay V n false 0<(V (n + 1)).2 ↔ c - a<d * G n := by
    have z := down n 0 zi; rcases lt_trichotomy (d * G n) (c - a) with l|e|g
    · have eq := z.2.2 (Or.inl ⟨l, rfl⟩); simp [eq, l.not_gt]
    · have eq := z.2.2 (Or.inr (Or.inl ⟨e, pp.le⟩)); simp [eq, e]
    · have ne : pay V n false 0≠(V (n + 1)).2 := by
        intro yes; rcases z.2.1 yes with ⟨l, _⟩|⟨eq, _⟩|⟨_, eq⟩
        · exact g.not_gt l
        · exact g.ne' eq
        · exact pp.ne eq
      exact iff_of_true (lt_of_le_of_ne z.1 ne) g
  refine ⟨V, valid, unique, gap, fun n z iz => ⟨(up n z iz).2, (down n z iz).2⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨n, l⟩
      exact ((loses n).1 l).trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) dd.le)
    · intro g; have DK : D<K := (lt_div_iff₀ dn).2 (by
        dsimp [h]; nlinarith only [eqk, mul_lt_mul_of_pos_left g pp])
      have eps := div_pos (sub_pos.mpr DK) Kp
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one eps hu
      have reach : G n=D := min_eq_left (by nlinarith only [(lt_div_iff₀ Kp).1 hn])
      exact ⟨n, (loses n).2 (reach ▸ g)⟩
  · intro crit n; have eq : K=D := (div_eq_iff dn.ne').2 (by
      dsimp [h]; nlinarith only [eqk, congrArg (fun t : ℝ => p * t) crit])
    have bound : G n≤K * (1 - h ^ n) := min_le_right ..
    rw [eq] at bound; have strict : G n<D := by nlinarith only [bound, mul_pos Dp (pow_pos hp n)]
    rw [crit]; exact mul_lt_mul_of_pos_left strict dd

end MathlibExt.GameTheory.ForecastHorizonUnlock
