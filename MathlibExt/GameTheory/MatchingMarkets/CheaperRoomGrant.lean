/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # A discontinuous rent grant and positive envy -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CheaperRoomGrant
open Finset

/-- **Positive envy after the cheaper room receives the grant.** The posted rent of
room one minus that of room two is $x$. A fixed grant $s$ reduces only the cheaper
room's rent, with an equal split at a tie. The tenants occupying rooms one and two
value room one above room two by $u$ and $l$, respectively. Each compares the two
rooms at their net rents and records only a positive advantage of the other's room.
Common rent levels cancel in this comparison. The value is the pair whose first component is
the positive envy of the tenant in room one, $\max(0,d-u)$, and whose second component is
that of the tenant in room two, $\max(0,l-d)$, where $d$ is the net rent of room one minus
that of room two: $x-s$ if $x<0$, $0$ if $x=0$ and $x+s$ if $x>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 17.1, p. 299, compares items after
prices are charged. The cheaper-room grant and two envy bills are specified here. -/
def envy (s l u x : ℝ) :=
  let d := if x<0 then x - s else if x=0 then 0 else x + s
  (max 0 (d - u), max 0 (l - d))

/-- **The best common envy bound is an infimum but is never reached.** Let $s$ be the
grant to the cheaper room, and let the tenants of rooms one and two value room one
above room two by $u$ and $l$, respectively, with $0<l<u<s$. For a posted rent
difference $x$ (room one minus room two), let $A(x)$ and $B(x)$ be the positive
envies of the tenants of rooms one and two given by `envy`. A finite lottery posts
differences $x_j\in[-1,1]$ with probabilities $w_j>0$ summing to $1$; call $e$
attainable when some such lottery has $\sum_j w_jA(x_j)\le e$ and
$\sum_j w_jB(x_j)\le e$. Put $E=l(s-u)/(l+s-u)$. Then $e$ is attainable exactly
when $E<e$. Moreover, for every $a$ with $0<a\le 1$, put $p=l/(l+s-u+a)$. Then
$0<p<1$, the lottery that posts $x=0$ with probability $1-p$ and $x=a$ with
probability $p$ gives $(1-p)A(0)+pA(a)=(1-p)B(0)+pB(a)=l(1-p)$, and
$E<l(1-p)\le E+a$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 17.1, p. 299, uses net utilities for
comparison. The unattained threshold and two-posting designs are derived here. -/
theorem cap (s l u : ℝ) (lp : 0 < l) (lu : l < u) (us : u < s) :
    let I := Set.Icc (-1 : ℝ) 1; let k := s - u; let E := l * k / (l + k)
    let works := fun e : ℝ => ∃ (J : Type) (_ : Fintype J) (w x : J → ℝ),
      (∀ j, 0<w j ∧ x j ∈ I) ∧ (∑ j, w j)=1 ∧
        (∑ j, w j * (envy s l u (x j)).1)≤e ∧ (∑ j, w j * (envy s l u (x j)).2)≤e
    (∀ e, works e ↔ E<e) ∧ ∀ a ∈ Set.Ioc (0 : ℝ) 1, let p := l / (l + k + a)
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((1 - p) * (envy s l u 0).1 + p * (envy s l u a).1)=l * (1 - p) ∧
      ((1 - p) * (envy s l u 0).2 + p * (envy s l u a).2)=l * (1 - p) ∧
      E<l * (1 - p) ∧ l * (1 - p)≤E + a := by
  intro I k E works; have kp : 0<k := sub_pos.mpr us
  have dp : 0<l + k := by linarith
  have ebase : E * (l + k)=l * k := div_mul_cancel₀ _ dp.ne'
  have ep : 0<E := div_pos (mul_pos lp kp) dp
  have el : E<l := (div_lt_iff₀ dp).2 (by nlinarith only [sq_pos_of_pos lp])
  have zero : envy s l u 0=(0, l) := by dsimp [envy]; simp only [lt_irrefl,↓reduceIte]; grind
  have plus a (ap : 0<a) : envy s l u a=(k + a, 0) := by
    dsimp [envy, k]; simp only [not_lt.mpr ap.le, ne_of_gt ap,↓reduceIte]; grind
  have second x (non : x≤0) : l≤(envy s l u x).2 := by dsimp [envy]; split_ifs <;> grind
  have mix a (ha : a ∈ Set.Ioc (0 : ℝ) 1) : let p := l / (l + k + a)
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ p * (k + a)=l * (1 - p) ∧ E<l * (1 - p) ∧ l * (1 - p)≤E + a := by
    intro p; have d : 0<l + k + a := by linarith [ha.1]
    have pos : 0<p := div_pos lp d
    have one : p<1 := (div_lt_one d).2 (by linarith [ha.1])
    have id : p * (l + k + a)=l := div_mul_cancel₀ _ d.ne'
    have v : (l * (1 - p)) * (l + k + a)=l * (k + a) := by
      nlinarith only [congrArg (fun z : ℝ => l * z) id]
    refine ⟨⟨pos, one⟩, by nlinarith only [id], ?_, ?_⟩
    · by_contra! no; nlinarith only [mul_le_mul_of_nonneg_right no d.le, v, ebase,
        mul_pos ha.1 (sub_pos.mpr el)]
    · by_contra! no; nlinarith only [mul_lt_mul_of_pos_right no d, v, ebase,
        mul_nonneg ha.1.le (show 0≤E + k + a by linarith [ha.1])]
  constructor
  · intro e; constructor
    · rintro ⟨J, inst, w, x, ok, norm, a, b⟩; classical
      by_cases existsPos : ∃ j, 0<x j
      · obtain ⟨i, xi⟩ := existsPos
        let A := fun j => (envy s l u (x j)).1; let B := fun j => (envy s l u (x j)).2
        have point j : l * k≤l * A j + k * B j := by
          by_cases pos : 0<x j
          · dsimp only [A, B]; rw [plus _ pos]; dsimp; nlinarith only [mul_pos lp pos]
          · have lo : 0≤A j := le_max_left ..
            have v := mul_le_mul_of_nonneg_left (second _ (le_of_not_gt pos)) kp.le
            nlinarith only [mul_nonneg lp.le lo, v]
        have strict : l * k<l * A i + k * B i := by
          dsimp only [A, B]; rw [plus _ xi]; dsimp; nlinarith only [mul_pos lp xi]
        have tot := sum_lt_sum (s := (univ : Finset J))
          (fun j _ => mul_le_mul_of_nonneg_left (point j) (ok j).1.le)
          ⟨i, mem_univ i, mul_lt_mul_of_pos_left strict (ok i).1⟩
        have rearr j : w j * (l * A j + k * B j)=l * (w j * A j) + k * (w j * B j) := by ring
        simp_rw [rearr] at tot; rw [← sum_mul, norm, sum_add_distrib,← mul_sum,← mul_sum] at tot
        apply (div_lt_iff₀ dp).2
        nlinarith only [tot, mul_le_mul_of_nonneg_left a lp.le, mul_le_mul_of_nonneg_left b kp.le]
      · push Not at existsPos
        have v := sum_le_sum (s := (univ : Finset J)) fun j _ =>
          mul_le_mul_of_nonneg_left (second (x j) (existsPos j)) (ok j).1.le
        rw [← sum_mul, norm, one_mul] at v; exact el.trans_le (v.trans b)
    · intro tol; let a := min 1 (e - E); let p := l / (l + k + a)
      have ia : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (sub_pos.mpr tol), min_le_left ..⟩
      obtain ⟨ip, id, _, le⟩ := mix a ia
      have bound : l * (1 - p)≤e := by linarith only [le, min_le_right 1 (e - E)]
      refine ⟨Bool, inferInstance, (fun j => if j then p else 1 - p),
        (fun j => if j then a else 0), ?_, ?_, ?_, ?_⟩
      · intro j; cases j <;> dsimp <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [ip.1, ip.2, ia.1, ia.2]
      · simp
      · rw [Fintype.sum_bool]; change p * (envy s l u a).1 + (1 - p) * (envy s l u 0).1≤e
        rw [zero, plus _ ia.1]; change p * (k + a) + (1 - p) * 0≤e
        change p * (k + a)=l * (1 - p) at id; nlinarith only [bound, id]
      · rw [Fintype.sum_bool]; change p * (envy s l u a).2 + (1 - p) * (envy s l u 0).2≤e
        rw [zero, plus _ ia.1]; change p * 0 + (1 - p) * l≤e; nlinarith only [bound]
  · intro a ha p; obtain ⟨ip, id, lower, upper⟩ := mix a ha
    rw [zero, plus _ ha.1]; dsimp only; exact ⟨ip, by linarith only [id], by ring, lower, upper⟩

end MathlibExt.GameTheory.CheaperRoomGrant
