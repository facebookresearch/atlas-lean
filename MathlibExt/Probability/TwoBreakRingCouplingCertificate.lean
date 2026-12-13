/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Two extremal breaks for robust local coupling on a ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan distinguishes probability laws by events. The
local coupling constraints and robust break certificate are established here.
-/

@[expose] public section

namespace MathlibExt.Probability.TwoBreakRingCouplingCertificate

open Finset

/-- **A local ring coupling with holding floors and two priced traffic budgets.**
Positions $i=0,\ldots,n-1$ have supply $r_i$ and requested mass $q_i$. At boundary
$i$, clockwise traffic $f_i$ enters position $i$ from the preceding position, and
$b_i$ goes the other way. Boundary $n$ repeats boundary zero. The allowed traffic at
each boundary has separate nonnegative amounts bounded by $u_i,v_i$. The amount
$h_i$ kept in place must be at least $l_i$. Charge clockwise flow at prices $p_i$
and reverse flow at $w_i$, once per boundary, within separate budgets $A,B$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares laws on a shared outcome space.
This constrained assignment model is defined here. -/
def fits (n : ℕ) (r q l u v p w : ℕ → ℝ) (A B : ℝ) (f b h : ℕ → ℝ) : Prop :=
  f n = f 0 ∧ b n = b 0 ∧
  (∀ i ≤ n, f i ∈ Set.Icc 0 (u i) ∧ b i ∈ Set.Icc 0 (v i)) ∧
  (∀ i < n, l i ≤ h i ∧ h i + f (i+1) + b i = r i ∧ h i + f i + b (i+1) = q i) ∧
  (∑ i ∈ range n,p i*f i) ≤ A ∧ (∑ i ∈ range n,w i*b i) ≤ B

private theorem net {n : ℕ} {r q l u v p w d f b h : ℕ → ℝ} {A B : ℝ}
    (ok : fits n r q l u v p w A B f b h) (drift : ∀ i < n, d (i + 1) - d i = r i - q i)
    {z : ℕ} (hz : z ≤ n) (cut : f z = 0 ∧ b z = 0) (i : ℕ) (hi : i ≤ n) :
    f i-b i = d i-d z := by
  have same (t : ℕ) (ht : t ≤ n) : f t-b t-d t = f 0-b 0-d 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨_,a,c⟩ := ok.2.2.2.1 t (by omega)
      linarith only [a,c,drift t (by omega),ih (by omega : t ≤ n)]
  have ea := same z hz; rw [cut.1,cut.2] at ea; linarith only [ea,same i hi]

/-- **Two extreme break tests certify all compatible simultaneous shutdowns.**
Consider a ring of at least three positions with nonnegative holding floors and both
traffic prices nonnegative. A cumulative imbalance $d$ returns to its initial value
after one lap and increases through each position by supply minus demand. Pick minimum
and maximum boundaries of $d$, both among the $n$ distinct boundaries. If a feasible
plan can close each of those boundaries separately, then any chosen boundary $z<n$
has a feasible plan closing precisely the boundaries with imbalance $d_z$. Moreover,
any feasible plan closing $z$ can close only boundaries with that value. Thus all the
shutdown sites may be imposed at once within one level, with the two original budgets.
The proof does not need the three-position minimum or nonnegative holding floors;
these specify the ring and mass conventions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan measures eventwise changes of a law. The
simultaneous-shutdown certificate with directional budgets is proved here. -/
theorem certificate (n : ℕ) (_ring : 3 ≤ n) (r q l u v p w d : ℕ → ℝ) (A B : ℝ)
    (loop : d n = d 0) (drift : ∀ i < n, d (i + 1) - d i = r i - q i)
    (prices : ∀ i < n, 0 ≤ p i ∧ 0 ≤ w i) (_floor : ∀ i < n, 0 ≤ l i)
    (lo hi : ℕ) (sites : lo < n ∧ hi < n)
    (bounds : ∀ i ≤ n, d lo ≤ d i ∧ d i ≤ d hi)
    (low : ∃ f b h, fits n r q l u v p w A B f b h ∧ f lo = 0 ∧ b lo = 0)
    (high : ∃ f b h, fits n r q l u v p w A B f b h ∧ f hi = 0 ∧ b hi = 0) :
    ∀ z<n, (∃ f b h, fits n r q l u v p w A B f b h ∧
      ∀ i<n, (f i=0 ∧ b i=0) ↔ d i=d z) ∧
      ∀ f b h, fits n r q l u v p w A B f b h → f z=0 → b z=0 →
        ∀ i<n, f i=0 → b i=0 → d i=d z := by
  obtain ⟨F,G,H,yes,cut⟩ := low; obtain ⟨U,V,W,ok,stop⟩ := high
  intro z hz; let f := fun i ↦ max (d i-d z) 0; let b := fun i ↦ max (d z-d i) 0
  let h := fun i ↦ r i-f (i+1)-b i
  have nf (i) (e : i ≤ n) : f i ≤ F i := by
    apply max_le _ (yes.2.2.1 i e).1.1
    linarith only [net yes drift sites.1.le cut i e,(bounds z hz.le).1,(yes.2.2.1 i e).2.1]
  have nb (i) (e : i ≤ n) : b i ≤ V i := by
    apply max_le _ (ok.2.2.1 i e).2.1
    linarith only [net ok drift sites.2.le stop i e,(bounds z hz.le).2,(ok.2.2.1 i e).1.1]
  have diff (i) : f i-b i=d i-d z := by
    dsimp [f,b]; rcases le_total (d z) (d i) with e|e
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
  constructor
  · refine ⟨f,b,h,⟨by simp [f,loop],by simp [b,loop],?_,?_,?_,?_⟩,?_⟩
    · intro i e; exact ⟨⟨le_max_right _ _,(nf i e).trans (yes.2.2.1 i e).1.2⟩,
        ⟨le_max_right _ _,(nb i e).trans (ok.2.2.1 i e).2.2⟩⟩
    · intro i e; obtain ⟨lh,lr,lq⟩ := yes.2.2.2.1 i e; obtain ⟨uh,ur,_⟩ := ok.2.2.2.1 i e
      refine ⟨?_,by dsimp [h]; ring,by dsimp [h]; linarith only [diff i,diff (i+1),drift i e]⟩
      dsimp only [h]; by_cases left : d (i+1) ≤ d z
      · have ff : f (i+1)=0 := max_eq_right (sub_nonpos.mpr left); rw [ff]
        linarith only [uh,ur,nb i e.le,(ok.2.2.1 (i+1) e).1.1]
      · by_cases rev : d z ≤ d i
        · have bb : b i=0 := max_eq_right (sub_nonpos.mpr rev); rw [bb]
          linarith only [lh,lr,nf (i+1) e,(yes.2.2.1 i e.le).2.1]
        · have ff : f (i+1)=d (i+1)-d z := max_eq_left (by linarith)
          have bb : b i=d z-d i := max_eq_left (by linarith); rw [ff,bb]
          linarith only [lh,lq,drift i e,(yes.2.2.1 i e.le).1.1,(yes.2.2.1 (i+1) e).2.1]
    · exact (sum_le_sum (fun i m ↦ mul_le_mul_of_nonneg_left (nf i (mem_range.mp m).le)
          (prices i (mem_range.mp m)).1)).trans yes.2.2.2.2.1
    · exact (sum_le_sum (fun i m ↦ mul_le_mul_of_nonneg_left (nb i (mem_range.mp m).le)
          (prices i (mem_range.mp m)).2)).trans ok.2.2.2.2.2
    · intro i _; constructor
      · rintro ⟨e,t⟩; linarith only [diff i,e,t]
      · intro e; simp [f,b,e]
  · intro F G H fit zf zb i ii fi bi; linarith only [net fit drift hz.le ⟨zf,zb⟩ i ii.le,fi,bi]

end MathlibExt.Probability.TwoBreakRingCouplingCertificate
