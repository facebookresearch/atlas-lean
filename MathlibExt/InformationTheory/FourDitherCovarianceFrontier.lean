/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **Four shifted roundings have three regimes of optimal positive covariance.**
Place four offsets on a circle of circumference one, allowing coincidences. Each rounds a
common input fraction $p$ upward when the same uniform phase falls in its arc of length $p$.
Given $0\le b\le1/2$, require every pair covariance, for every $p$ in the unit interval,
to be at least $-b^2$. Then the least attainable upper bound on all those covariances is
$1/4-A$, where $A=\max(b/3,\min(3b-1,b/2))$. More precisely, for every $0\le a\le1/4$,
the upper bound $1/4-a$ is simultaneously attainable exactly when $a\le A$. Thus the
largest usable spacing follows $b/3$ up to $b=3/8$, then $3b-1$ up to $b=2/5$, then $b/2$.
In the middle interval an optimal design has successive gaps $1-2b,3b-1,1-2b,b$; it does
not put the four offsets on one short arc. Only the shared phase is random; the offsets stay
fixed across input fractions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §24.1, p. 477, discusses scalar quantization.
Proved here: the attainable covariance budgets for four phase-shifted roundings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_dither_covariance_frontier (b : ℝ)
    (band : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let dist:=fun t : ℝ=>min t (1-t)
    let cov:=fun d p : ℝ=>let q:=min p (1-p); max 0 (q-d)-q^2
    let ds:=fun x y z w : ℝ=>[dist x,dist y,dist z,dist w,dist (x+y),dist (y+z)]
    let fits:=fun a x y z w : ℝ=>0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤w ∧ x+y+z+w=1 ∧
      ∀ d∈ds x y z w,∀ p∈Set.Icc (0:ℝ) 1, -(b^2)≤cov d p ∧ cov d p≤1/4-a
    let A:=max (b/3) (min (3*b-1) (b/2))
    (∀ a∈Set.Icc (0:ℝ) (1/4),(∃ x y z w,fits a x y z w) ↔ a≤A) ∧
      (3/8≤b → b≤2/5 → fits A (1-2*b) (3*b-1) (1-2*b) b) := by
  intro D C ds fits A; rcases band with ⟨lo,hi⟩
  have metric a d (ha : a∈Set.Icc (0:ℝ) (1/4)) (hd : d∈Set.Icc (0:ℝ) (1/2)) :
      (∀ p∈Set.Icc (0:ℝ) 1, -(b^2)≤C d p ∧ C d p≤1/4-a) ↔ a≤d ∧ d≤b := by
    rcases ha with ⟨_,ah⟩; rcases hd with ⟨dl,dh⟩; constructor
    · intro h; have left:=(h d ⟨dl,by linarith⟩).1
      have right:=(h (1/2) (by constructor <;> norm_num)).2
      dsimp only [C] at left right
      rw [min_eq_left (by linarith : d≤1-d),sub_self,max_self] at left
      norm_num at right
      refine ⟨by linarith [right.2],?_⟩
      by_contra! bad; nlinarith only [left,mul_pos (sub_pos.mpr bad) (by linarith : 0<d+b)]
    · rintro ⟨ad,db⟩ p ⟨pl,pu⟩; let q:=min p (1-p)
      have qp : 0≤q := le_min pl (by linarith); have qu : q≤1/2 := by
        apply min_le_iff.mpr; by_cases h : p≤1/2
        · exact Or.inl h
        · exact Or.inr (by linarith)
      change -(b^2)≤max 0 (q-d)-q^2 ∧ max 0 (q-d)-q^2≤1/4-a
      rcases le_total q d with h|h
      · rw [max_eq_left (by linarith)]; constructor
        · nlinarith only [sq_le_sq' (by linarith : -b≤q) (h.trans db)]
        · nlinarith only [sq_nonneg q,ah]
      · rw [max_eq_right (by linarith)]; constructor
        · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1-q-d by linarith),
            sq_le_sq' (by linarith : -b≤d) db]
        · nlinarith only [sq_nonneg (q-1/2),ad]
  have distbox t (h : t∈Set.Icc (0:ℝ) 1) : D t∈Set.Icc (0:ℝ) (1/2) := by
    refine ⟨le_min h.1 (by linarith [h.2]),min_le_iff.mpr ?_⟩
    by_cases g : t≤1/2
    · exact Or.inl g
    · exact Or.inr (by linarith)
  let good:=fun a t : ℝ=>a≤t ∧ a≤1-t ∧ (t≤b ∨ 1-t≤b)
  have unfoldFit a x y z w (ha : a∈Set.Icc (0:ℝ) (1/4)) (hx : 0≤x) (hy : 0≤y)
      (hz : 0≤z) (hw : 0≤w) (sum : x+y+z+w=1) : fits a x y z w ↔
      good a x ∧ good a y ∧ good a z ∧ good a w ∧ good a (x+y) ∧ good a (y+z) := by
    have term t (h : t∈Set.Icc (0:ℝ) 1) :
        (∀ p∈Set.Icc (0:ℝ) 1, -(b^2)≤C (D t) p ∧ C (D t) p≤1/4-a) ↔ good a t := by
      rw [metric a _ ha (distbox t h)]; simp only [D,good,le_min_iff,min_le_iff,and_assoc]
    simp only [fits,ds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,
      hx,hy,hz,hw,sum,true_and,term _ (show x∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show y∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show z∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show w∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show x+y∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show y+z∈Set.Icc (0:ℝ) 1 by constructor <;> linarith)]
  have middle a (ha : a∈Set.Icc (0:ℝ) (1/4)) (u : 2*a≤b) (v : 1+a≤3*b)
      (small : 3*a+b≤1) : fits a ((1-a-b)/2) a ((1-a-b)/2) b := by
    apply (unfoldFit _ _ _ _ _ ha (by linarith [ha.2]) ha.1 (by linarith [ha.2]) lo (by ring)).mpr
    dsimp only [good]; repeat' first | apply And.intro | left; linarith [ha.1,ha.2]
    all_goals linarith [ha.1,ha.2]
  constructor
  · intro a ha; constructor
    · rintro ⟨x,y,z,w,h⟩; have hh:=h; obtain ⟨hx,hy,hz,hw,sum,_⟩:=hh
      obtain ⟨xx,yy,zz,ww,xy,yz⟩:=(unfoldFit _ _ _ _ _ ha hx hy hz hw sum).mp h
      change a≤max (b/3) (min (3*b-1) (b/2)); rw [le_max_iff,le_min_iff]
      by_cases l : 3*a≤b
      · exact Or.inl (by linarith)
      have ax:=xx.1; have ay:=yy.1; have az:=zz.1; have aw:=ww.1
      have ux:=xx.2.2.resolve_right (by intro h; apply l; linarith)
      have uy:=yy.2.2.resolve_right (by intro h; apply l; linarith)
      have uz:=zz.2.2.resolve_right (by intro h; apply l; linarith)
      have uw:=ww.2.2.resolve_right (by intro h; apply l; linarith)
      right; rcases xy.2.2 with e|e <;> rcases yz.2.2 with g|g <;> constructor <;> linarith
    · intro h; change a≤max (b/3) (min (3*b-1) (b/2)) at h
      rw [le_max_iff,le_min_iff] at h; rcases h with h|⟨v,u⟩
      · refine ⟨a,a,a,1-3*a,(unfoldFit _ _ _ _ _ ha ha.1 ha.1 ha.1 (by linarith [ha.2])
          (by ring)).mpr ?_⟩; dsimp only [good]
        repeat' first | apply And.intro | (first | left; linarith [ha.1,ha.2] | right; linarith)
        all_goals linarith [ha.1,ha.2]
      · by_cases g : 3*a+b≤1
        · exact ⟨_,_,_,_,middle _ ha (by linarith) (by linarith) g⟩
        · refine ⟨a,a,a,1-3*a,(unfoldFit _ _ _ _ _ ha ha.1 ha.1 ha.1 (by linarith [ha.2])
            (by ring)).mpr ?_⟩; dsimp only [good]
          repeat' first | apply And.intro | left; linarith [ha.1,ha.2]
          all_goals linarith [ha.1,ha.2]
  · intro l h; have e : A=3*b-1 := by
      dsimp only [A]; rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    rw [e]; convert middle (3*b-1) ⟨by linarith,by linarith⟩ (by linarith) (by linarith)
      (by linarith) using 1 <;> ring

end InformationTheory
