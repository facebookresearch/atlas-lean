/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private def marked (x y : ℝ) (on : Bool) := if on then x else y

private theorem pairJump (l h u v : ℝ) (lh : l ≤ h) (uv : u ≤ v) (a b c d : Bool) :
    |(marked h l a*marked v u b+marked h l (!a)*marked v u (!b))-
      (marked h l c*marked v u d+marked h l (!c)*marked v u (!d))|=
      if (a==b)=(c==d) then 0 else (h-l)*(v-u) := by
  have pos := mul_nonneg (sub_nonneg.mpr lh) (sub_nonneg.mpr uv)
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [marked,Bool.not_false,Bool.not_true,BEq.rfl,beq_true,beq_false,Bool.true_eq_false,
      Bool.false_eq_true,↓reduceIte,add_comm,sub_self,abs_zero] <;>
    first | (rw [abs_of_nonneg (by nlinarith only [pos])]; ring) |
      (rw [abs_of_nonpos (by nlinarith only [pos])]; ring)

/-- **A star of time pairs achieves the best possible separation of two anonymous lifetimes.**
For two independent jobs, suppose the unordered survival levels at each audit are known.
In each chronological block the lower and upper traces decrease weakly, stay distinct,
and each earlier lower level lies strictly below the later upper one. Every level after
a block boundary is no larger than the preceding block's lowest level. Either job may
start on top. For two audit times, the reading compared below is the sum of the products of
same-job survival levels at the two times. Read probabilistically, it is meant as the known
later mean of the total surviving count minus the covariance of the two counts; that identity
is not formalized here. Let $r_b$ attain the widest gap in block $b$, with $p$ and $s$ indexing
the widest and narrowest of those block peaks, respectively. Assume $p\ne s$.
Every two feasible assignments not related by a global interchange differ by at least
the product of these two peak gaps at one comparison from $r_p$ to another block peak.
This separation cannot improve even using every pair of times: two feasible assignments
not related by interchange have differences at most that product everywhere. When used
as probabilities the levels lie in $[0,1]$; the algebraic result allows real levels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent choices of the two job
lifetimes. The peak-time design and its optimal uniform separation are proved here. -/
theorem anonymous_lifetime_star_margin {B I : Type*} [LinearOrder B] [LinearOrder I]
    (l h : B → I → ℝ) (r : B → I) (p s : B) (diff : p ≠ s)
    (live : ∀ b i, l b i < h b i) (low : ∀ b, Antitone (l b)) (high : ∀ b, Antitone (h b))
    (overlap : ∀ b i j, i < j → l b i < h b j)
    (apart : ∀ b c, b < c → ∀ i j, h c j ≤ l b i)
    (peak : ∀ b i, h b i - l b i ≤ h b (r b) - l b (r b))
    (wide : ∀ b, h b (r b) - l b (r b) ≤ h p (r p) - l p (r p))
    (narrow : ∀ b, h s (r s) - l s (r s) ≤ h b (r b) - l b (r b)) :
    let gap := fun b i => h b i-l b i
    let X := fun (w : B → I → Bool) b i => if w b i then h b i else l b i
    let alt := fun (w : B → I → Bool) b i => !(w b i)
    let falls := fun (x : B → I → ℝ) => (∀ b,Antitone (x b)) ∧ ∀ b c,b < c → ∀ i j,x c j≤x b i
    let ok := fun w => falls (X w) ∧ falls (X (alt w))
    let different := fun w v => w≠v ∧ w≠alt v
    let read := fun w b i c j => X w b i*X w c j+X (alt w) b i*X (alt w) c j
    let margin := gap s (r s)*gap p (r p)
    (∀ w v,ok w → ok v → different w v → ∃ c,c≠p ∧
      margin≤|read w p (r p) c (r c)-read v p (r p) c (r c)|) ∧
      ∃ w v,ok w ∧ ok v ∧ different w v ∧ ∀ b i c j,
        |read w b i c j-read v b i c j|≤margin := by
  classical
  intro gap X alt falls ok different read margin
  have jump w v b i c j : |read w b i c j-read v b i c j|=
      if (w b i==w c j)=(v b i==v c j) then 0 else gap b i*gap c j :=
    pairJump _ _ _ _ (live b i).le (live c j).le _ _ _ _
  have constant {w : B → I → Bool} (good : ok w) (b : B) (i : I) : w b i=w b (r b) := by
    have same (u v : I) (uv : u < v) : w b u=w b v := by
      have e := good.1.1 b uv.le; have f := good.2.1 b uv.le
      cases a : w b u <;> cases d : w b v <;> simp_all [X,alt] <;> linarith [overlap b u v uv]
    rcases lt_trichotomy i (r b) with z|z|z
    · exact same _ _ z
    · rw [z]
    · exact (same _ _ z).symm
  have feasible (f : B → Bool) : ok (fun b _ => f b) := by
    have dec (z : B → Bool) : falls (X (fun b _ => z b)) := by
      constructor
      · intro b; cases e : z b <;> simp only [X,e,Bool.false_eq_true,ite_false,ite_true] <;>
          first | exact low b | exact high b
      · intro b c bc i j; have o := apart b c bc i j
        cases e : z b <;> cases f : z c <;> simp [X,e,f] <;> linarith [live b i,live c j]
    exact ⟨dec f,dec (fun b => !(f b))⟩
  constructor
  · intro w v ow ov ne
    have someC : ∃ c,(w p (r p)==w c (r c))≠(v p (r p)==v c (r c)) := by
      by_contra! same
      by_cases atP : w p (r p)=v p (r p)
      · apply ne.1; funext c j; rw [constant ow c j,constant ov c j]; have eq := same c
        cases a : w p (r p) <;> cases b : v p (r p) <;> cases d : w c (r c) <;>
          cases e : v c (r c) <;> simp_all
      · apply ne.2; funext c j; dsimp only [alt]; rw [constant ow c j,constant ov c j]
        have eq := same c
        cases a : w p (r p) <;> cases b : v p (r p) <;> cases d : w c (r c) <;>
          cases e : v c (r c) <;> simp_all
    obtain ⟨c,hc⟩ := someC
    refine ⟨c,fun eq => hc (by simp [eq]),?_⟩
    rw [jump,ite_eq_right hc]; dsimp only [margin]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (narrow c) (sub_nonneg.mpr (live p (r p)).le)
  · let w := fun (_ : B) (_ : I) => false
    let v := fun (b : B) (_ : I) => decide (b=s)
    have ne : different w v := by
      constructor
      · intro e; have eq := congrFun (congrFun e s) (r s); simp [w,v] at eq
      · intro e; have eq := congrFun (congrFun e p) (r p); simp [w,v,alt,diff] at eq
    refine ⟨w,v,feasible _,feasible _,ne,?_⟩; intro b i c j
    have non b i : 0≤gap b i := (sub_pos.mpr (live b i)).le
    have top b i : gap b i≤gap p (r p) := (peak b i).trans (wide b)
    rw [jump]; split_ifs with eq
    · exact mul_nonneg (non _ _) (non _ _)
    · have one : b=s ∨ c=s := by
        by_contra! no; apply eq; simp [w,v,no.1,no.2]
      rcases one with e|e
      · subst b; exact mul_le_mul (peak s i) (top c j) (non c j) (non _ _)
      · subst c; dsimp only [margin]; rw [mul_comm]; exact mul_le_mul (peak s j) (top b i)
          (non b i) (non _ _)

end MathlibExt.Probability
