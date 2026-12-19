/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Endpoint disagreement ranges with pinned interior marginals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies observations in temporal order. The coupling criterion
for a biased sequence of pair readings is local.
-/

@[expose] public section

namespace MathlibExt.Probability.BiasedEndpointParityCorridor

private def localOK (a b d : ℝ) := |a-b|≤d ∧ d≤min (a+b) (2-a-b)

/-- **Feasible endpoint disagreement with all intermediate binary marginals fixed.**
Initially the first and current bit coincide, with one-probability $a$. Each new pair
$(q,d)$ prepended to the survey gives the new one-probability and the disagreement
with its predecessor. In a three-bit table let $z$ be the all-one mass. The remaining
seven masses are determined by $z$, the three marginals, and the three pair readings.
Requiring them to be nonnegative permits a distribution for the new bit conditional
on the first and previous bits, without imposing a Markov or independence assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies the order of samples on a walk. The biased binary
survey and its endpoint coupling constraints are defined here. -/
def fit (a : ℝ) : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | [], p, x => p=a ∧ x=0
  | (q,d)::s, r, y => r=q ∧ ∃ p x, fit a s p x ∧
    let A := (a+p-x)/2; let B := (p+r-d)/2; let C := (a+r-y)/2
    ∃ z : ℝ, 0≤z ∧ 0≤A-z ∧ 0≤B-z ∧ 0≤C-z ∧ 0≤a-A-C+z ∧ 0≤p-A-B+z ∧
      0≤r-B-C+z ∧ 0≤1-a-p-r+A+B+C-z

private theorem triple {a p r x d y : ℝ} (ax : localOK a p x) (pd : localOK p r d) :
    (let A := (a+p-x)/2; let B := (p+r-d)/2; let C := (a+r-y)/2
     ∃ z : ℝ, 0≤z ∧ 0≤A-z ∧ 0≤B-z ∧ 0≤C-z ∧ 0≤a-A-C+z ∧ 0≤p-A-B+z ∧
       0≤r-B-C+z ∧ 0≤1-a-p-r+A+B+C-z) ↔ localOK a r y ∧ localOK x d y := by
  dsimp only; unfold localOK at *; simp only [abs_le,le_min_iff] at *
  constructor
  · rintro ⟨z,h⟩; obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩ := h; exact ⟨⟨⟨by linarith,by linarith⟩,
      by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨one,two⟩
    let A := (a+p-x)/2; let B := (p+r-d)/2; let C := (a+r-y)/2
    let z := max (max 0 (A+C-a)) (max (A+B-p) (B+C-r))
    refine ⟨z,?_⟩; change 0≤z ∧ 0≤A-z ∧ 0≤B-z ∧ 0≤C-z ∧ 0≤a-A-C+z ∧ 0≤p-A-B+z ∧
      0≤r-B-C+z ∧ 0≤1-a-p-r+A+B+C-z
    have l : 0≤z ∧ A+C-a≤z ∧ A+B-p≤z ∧ B+C-r≤z := by dsimp [z]; grind
    have u : z≤A ∧ z≤B ∧ z≤C ∧ z≤1-a-p-r+A+B+C := by
      dsimp [z,A,B,C]
      simp only [max_le_iff]
      rcases ax with ⟨⟨_,_⟩,_,_⟩
      rcases pd with ⟨⟨_,_⟩,_,_⟩
      rcases one with ⟨⟨_,_⟩,_,_⟩; rcases two with ⟨⟨_,_⟩,_,_⟩; and_intros <;> linarith
    rcases l with ⟨_,_,_,_⟩; rcases u with ⟨_,_,_,_⟩; and_intros <;> linarith

/-- **Current one-probability of a path survey.**
The list is in reverse chronological order. At a nonempty list use the latest reported
marginal, and at an empty list use the initial one-probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan treats sequences of states as walk observations. The marginal
convention here is local. -/
def last (a : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => a
  | (p,_)::_ => p
/-- **Consistency of the supplied adjacent binary readings.**
For each consecutive pair check the new marginal belongs to the unit interval and
that the stated disagreement lies between the two-variable Fréchet bounds. These
checks do not impose independent transitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies ordered visits in a walk. These adjacent marginal
checks are defined here. -/
def sound (a : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (p,d)::s => sound a s ∧ p∈Set.Icc 0 1 ∧
      abs (last a s-p)≤d ∧ d≤min (last a s+p) (2-last a s-p)
/-- **Unclipped parity bounds from the edge rates only.**
Starting from zero disagreement, extend both bounds through every edge in time order.
The first component of each pair is its site marginal and is not used in this calculation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan considers sequential observations. The interval recursion here
is a local convention. -/
def corridor : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (0,0)
  | (_,d)::s => let ⟨l,h⟩ := corridor s; (max 0 (max (l-d) (d-h)),min 1 (min (h+d) (2-l-d)))

private theorem present (a) (unit : a ∈ Set.Icc 0 1) (s) (ok : sound a s) :
    ∃ x,fit a s (last a s) x := by
  induction s with
  | nil => exact ⟨0,rfl,rfl⟩
  | cons head s ih =>
    rcases head with ⟨q,d⟩
    obtain ⟨prior,qu,pd⟩ := ok
    change localOK (last a s) q d at pd
    obtain ⟨x,old⟩ := ih prior
    let p := last a s
    have ax : localOK a p x := by
      cases s with
      | nil =>
        obtain ⟨p0,x0⟩ := old; dsimp [p,last]
        simp [x0,localOK,unit.1]; linarith [unit.1,unit.2]
      | cons hd tl =>
        obtain ⟨p0,z,prev,ear,table⟩ := old
        dsimp [p]; dsimp only at table; obtain ⟨t,h⟩ := table
        unfold localOK
        simp only [abs_le,le_min_iff]
        rcases h with ⟨_,_,_,_,_,_,_,_⟩
        and_intros <;> linarith
    have ex : ∃ y,localOK a q y ∧ localOK x d y := by
      unfold localOK at *; simp only [abs_le,le_min_iff] at *
      refine ⟨max (max (a-q) (q-a)) (max (x-d) (d-x)),?_⟩
      rcases ax with ⟨⟨_,_⟩,_,_⟩; rcases pd with ⟨⟨_,_⟩,_,_⟩
      have qa := qu.1; have qb := qu.2; have aa := unit.1; have ab := unit.2
      simp only [max_le_iff]; and_intros <;> grind
    obtain ⟨y,fy,ty⟩ := ex; exact ⟨y,rfl,p,x,old,(triple ax pd).2 ⟨fy,ty⟩⟩

private theorem path_range {a : ℝ} (pa : a ∈ Set.Ioo 0 1) (s : List (ℝ × ℝ)) :
    sound a s → ∀ y, fit a s (last a s) y ↔ y∈Set.Icc (corridor s).1 (corridor s).2 ∧
      |a-last a s|≤y ∧ y≤min (a+last a s) (2-a-last a s) := by
  intro valid; change ∀ y,fit a s (last a s) y ↔ _ ∧ localOK a (last a s) y
  have unit : a∈Set.Icc 0 1 := ⟨pa.1.le,pa.2.le⟩
  induction s with
  | nil => intro y; change (a=a ∧ y=0) ↔ y∈Set.Icc 0 0 ∧ localOK a a y; simp [localOK]; grind
  | cons head w ih =>
    rcases head with ⟨q,d⟩; obtain ⟨legalW,qu,pd⟩ := valid; change localOK (last a w) q d at pd
    let p := last a w; let l := (corridor w).1; let h := (corridor w).2
    have old (x) : fit a w p x ↔ (l≤x ∧ x≤h) ∧ localOK a p x := ih legalW x
    obtain ⟨x₀,f₀⟩ := present a unit w legalW; obtain ⟨⟨l0,h0⟩,p0⟩ := (old x₀).1 f₀
    intro y; change (q=q ∧ ∃ p' x,fit a w p' x ∧ _) ↔ (_ ∧ _) ∧ localOK a q y
    have last_eq (p' x) (f : fit a w p' x) : p'=p := by cases w with
      | nil => exact f.1
      | cons a b => exact f.1
    constructor
    · rintro ⟨_,p',x,fit',t⟩; obtain rfl := last_eq p' x fit'; obtain ⟨⟨lx,xh⟩,ax⟩ := (old x).1 fit'
      obtain ⟨ay,dy⟩ := (triple ax pd).1 t
      refine ⟨⟨?_,?_⟩,ay⟩
      all_goals unfold localOK at dy ay; simp only [abs_le,le_min_iff] at dy ay
      all_goals change l≤x at lx; change x≤h at xh
      · change max 0 (max (l-d) (d-h))≤y; simp only [max_le_iff]; grind
      · change y≤min 1 (min (h+d) (2-l-d)); simp only [le_min_iff]; grind
    · rintro ⟨⟨yl,yh⟩,ay⟩
      change max 0 (max (l-d) (d-h))≤y at yl; change y≤min 1 (min (h+d) (2-l-d)) at yh
      simp only [max_le_iff] at yl; simp only [le_min_iff] at yh
      let x := max (max l (a-p)) (max (p-a) (max (y-d) (d-y)))
      have witness : l≤x ∧ x≤h ∧ localOK a p x ∧ localOK x d y := by
        have qa := qu.1; have qb := qu.2; have aa := unit.1; have ab := unit.2
        change localOK p q d at pd
        unfold localOK at ay p0 pd ⊢; simp only [abs_le,le_min_iff] at ay p0 pd ⊢
        rcases ay with ⟨⟨_,_⟩,_,_⟩; rcases p0 with ⟨⟨_,_⟩,_,_⟩; rcases pd with ⟨⟨_,_⟩,_,_⟩
        rcases yl with ⟨_,_,_⟩; rcases yh with ⟨_,_,_⟩
        dsimp only [x]; simp only [max_le_iff]; and_intros <;> grind
      exact ⟨rfl,p,x,(old _).2 ⟨⟨witness.1,witness.2.1⟩,witness.2.2.1⟩,
        (triple witness.2.2.1 pd).2 ⟨ay,witness.2.2.2⟩⟩


private theorem same_span {s t : List (ℝ × ℝ)} (h : s.map Prod.snd = t.map Prod.snd) :
    corridor s=corridor t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [corridor]
  | cons hd s ih =>
    cases t with
    | nil => simp at h
    | cons z t =>
      have e := List.cons.inj h
      simp only [corridor,ih e.2,e.1]

/-- **Recalibrating biased interior sites preserves the exact joint endpoint range.**
Start two distinct path surveys at the same one-probability $0<a<1/2$. Each has at
least three edges. Their final marginals and their lists of edge rates agree. At each
later site prescribe its one-probability in $[0,1]$ and a disagreement rate $d$ with
its predecessor, consistent with those two marginals. Input the sites in reverse time
order. From $[l,h]=[0,0]$ update using each edge rate alone, in chronological order:
the new bounds are $\max(0,l-d,d-h)$ and $\min(1,h+d,2-l-d)$. Intersect the final
interval with $[|a-r|,\min(a+r,2-a-r)]$ for the last marginal $r$. Every point of
that intersection, and no other endpoint disagreement, has a coupling respecting all
given site biases in each survey separately. The two couplings need not use the same
randomness. Internal marginals enter the local checks but not the corridor update.
The proof does not use the three-edge minimum or distinctness of the surveys; these
specify an actual interior recalibration rather than a single marginal feasibility test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies samples observed in order along walks. The endpoint
range with prescribed interior biases is proved here. -/
theorem range {a : ℝ} (pa : a ∈ Set.Ioo 0 (1 / 2)) (s t : List (ℝ × ℝ))
    (_depth : 3 ≤ s.length) (_changed : s ≠ t) (validS : sound a s) (validT : sound a t)
    (edges : s.map Prod.snd = t.map Prod.snd) (ends : last a s = last a t) (y : ℝ) :
    (fit a s (last a s) y ∧ fit a t (last a t) y) ↔
      y ∈ Set.Icc (corridor s).1 (corridor s).2 ∧
        |a-last a s| ≤ y ∧ y ≤ min (a+last a s) (2-a-last a s) := by
  have unit : a∈Set.Ioo 0 1 := ⟨pa.1,by linarith only [pa.2]⟩
  rw [path_range unit s validS y,path_range unit t validT y,←same_span edges,←ends,and_self]

end MathlibExt.Probability.BiasedEndpointParityCorridor
