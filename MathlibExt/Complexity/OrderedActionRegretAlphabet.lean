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
open Finset Set

private theorem mixedEnds (a b e : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pe : 0 ≤ e) :
    (∃ t∈Set.Icc (0:ℝ) 1,a*t≤e ∧ b*(1-t)≤e) ↔ a*b≤e*(a+b) := by
  constructor
  · rintro ⟨t,_,h,k⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) pb,mul_nonneg (sub_nonneg.mpr k) pa]
  · intro h; by_cases z : a+b=0
    · refine ⟨0,⟨le_rfl,by norm_num⟩,by simpa using pe,?_⟩; linarith
    · have p : 0<a+b := lt_of_le_of_ne (add_nonneg pa pb) (Ne.symm z)
      refine ⟨b/(a+b),⟨div_nonneg pb p.le,(div_le_one p).mpr (by linarith)⟩,?_,?_⟩
      · rw [←mul_div_assoc]; exact (div_le_iff₀ p).mpr h
      · have id : b*(1-b/(a+b))=a*b/(a+b) := by field_simp; ring
        rw [id]; exact (div_le_iff₀ p).mpr h

/-- **Chains of incompatible scores price a message alphabet for randomized decisions.**
A sender sees one of $n$ ordered scores $0<1<\dots<n-1$ and sends one of $k$ labels; the
receiver knows its own type $i$, from an arbitrary set of types, and takes a binary action. For
each type $i$ the payoff gain $v_i(x)$ from acting rather than declining increases weakly with
the score $x$. Write $a_i(x)=\max(-v_i(x),0)$ and $b_i(x)=\max(v_i(x),0)$ for the losses from
acting and from declining. Fix a tolerance $e\ge0$. An encoding $f$ of scores by labels works
if there are acting probabilities $g(i,m)\in[0,1]$, depending on the type $i$ and the label
$m$, such that in every cell, that is, for every type $i$ and score $x$, with $t=g(i,f(x))$,
the expected regret $a_i(x)t+b_i(x)(1-t)$ is at most $e$; as one of $a_i(x)$, $b_i(x)$ is
zero, this means $a_i(x)t\le e$ and $b_i(x)(1-t)\le e$. Call scores
$x<y$ incompatible if some type $i$ has $a_i(x)b_i(y)>e(a_i(x)+b_i(y))$. Then an alphabet of
$k$ labels suffices, that is, some encoding into $k$ labels works, if and only if every set of
pairwise incompatible scores has at most $k$ members. In that case some monotone encoding,
whose label classes are intervals of scores in order, works.

Source: derived here. -/
theorem ordered_action_regret_alphabet {I : Type*} (n k : ℕ) (v : I → Fin n → ℝ)
    (mono : ∀ i, Monotone (v i)) (e : ℝ) (pe : 0 ≤ e) :
    let A := fun i x => max (-(v i x)) 0; let B := fun i x => max (v i x) 0
    let bad := fun x y => ∃ i,e*(A i x+B i y)<A i x*B i y
    let bound := ∀ S : Finset (Fin n),(∀ x∈S,∀ y∈S,x<y → bad x y) → S.card≤k
    let ok := fun (f : Fin n → Fin k) (g : I → Fin k → ℝ) => ∀ i x,
      let t := g i (f x); t∈Set.Icc (0:ℝ) 1 ∧ A i x*t≤e ∧ B i x*(1-t)≤e
    ((∃ f g,ok f g) ↔ bound) ∧ (bound → ∃ f,Monotone f ∧ ∃ g,ok f g) := by
  classical
  intro A B bad bound ok
  have pa i x : 0≤A i x := le_max_right ..; have pb i x : 0≤B i x := le_max_right ..
  have left i : Antitone (A i) := fun _ _ h => max_le_max (neg_le_neg (mono i h)) le_rfl
  have right i : Monotone (B i) := fun _ _ h => max_le_max (mono i h) le_rfl
  have extend x y z (h : bad x y) (le : y≤z) : bad x z := by
    obtain ⟨i,loss⟩ := h; refine ⟨i,?_⟩
    have high : e<A i x := by
      by_contra! small
      nlinarith only [loss,mul_nonneg (sub_nonneg.mpr small) (pb i y),mul_nonneg pe (pa i x)]
    nlinarith only [loss,mul_nonneg (sub_nonneg.mpr high.le) (sub_nonneg.mpr (right i le))]
  have diag x : ¬bad x x := by
    rintro ⟨i,lt⟩; dsimp only [A,B] at lt; rcases le_total (v i x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)] at lt
      nlinarith only [lt,mul_nonpos_of_nonneg_of_nonpos pe h]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)] at lt; nlinarith only [lt,mul_nonneg pe h]
  let pack := fun (s : Finset (Fin n)) => ∀ x∈s,∀ y∈s,x<y → bad x y
  have construct (cost : bound) : ∃ f,Monotone f ∧ ∃ g,ok f g := by
    let fam := fun x => univ.powerset.filter fun s => pack s ∧ ∀ y∈s,y<x ∧ bad y x
    let c := fun x => (fam x).sup card
    have member x s : s∈fam x ↔ pack s ∧ ∀ y∈s,y<x ∧ bad y x := by simp [fam]
    have witness x : ∃ s∈fam x,c x=s.card := by
      apply exists_mem_eq_sup; exact ⟨∅,(member x ∅).mpr (by simp [pack])⟩
    have add x s (hs : s∈fam x) : pack (insert x s) ∧ x∉s := by
      obtain ⟨old,below⟩ := (member x s).mp hs
      refine ⟨?_,fun h => lt_irrefl x (below _ h).1⟩
      intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|a0 <;> rcases mem_insert.mp hb with rfl|b0
      · exact (lt_irrefl _ ab).elim
      · exact ((below _ b0).1.not_gt ab).elim
      · exact (below _ a0).2
      · exact old _ a0 _ b0 ab
    have cap x : c x<k := by
      obtain ⟨s,hs,sz⟩ := witness x; obtain ⟨good,ne⟩ := add x s hs
      have room := cost _ good; rw [card_insert_of_notMem ne,←sz] at room; omega
    have sorted : Monotone c := by
      intro x y le; obtain ⟨s,hs,sz⟩ := witness x; rw [sz]
      obtain ⟨h,b⟩ := (member x s).mp hs
      exact le_sup ((member y s).mpr ⟨h,fun a ha =>
        ⟨(b a ha).1.trans_le le,extend _ _ _ (b a ha).2 le⟩⟩)
    have sep x y (xy : x<y) (h : bad x y) : c x<c y := by
      obtain ⟨s,hs,sz⟩ := witness x; obtain ⟨good,ne⟩ := add x s hs
      have ok : insert x s∈fam y := by
        apply (member ..).mpr; refine ⟨good,?_⟩; intro a ha
        rcases mem_insert.mp ha with rfl|a0
        · exact ⟨xy,h⟩
        · have old := ((member x s).mp hs).2 a a0; exact ⟨old.1.trans xy,extend _ _ _ old.2 xy.le⟩
      have more : (insert x s).card≤c y := le_sup ok
      rw [card_insert_of_notMem ne,←sz] at more; omega
    let f := fun x => (⟨c x,cap x⟩ : Fin k)
    have choice (i : I) (j : Fin k) : ∃ t,∀ x,f x=j →
        t∈Set.Icc (0:ℝ) 1 ∧ A i x*t≤e ∧ B i x*(1-t)≤e := by
      let s := univ.filter fun x => f x=j
      by_cases live : s.Nonempty
      · let l := s.min' live; let r := s.max' live
        have hl := s.min'_mem live; have hr := s.max'_mem live
        have same : c l=c r := congrArg Fin.val
          ((mem_filter.mp hl).2.trans (mem_filter.mp hr).2.symm)
        have no : ¬bad l r := by
          intro h; have lr : l≤r := s.min'_le _ hr; rcases lr.eq_or_lt with eq|lt
          · exact diag _ (eq ▸ h)
          · exact (sep _ _ lt h).ne same
        have le : A i l*B i r≤e*(A i l+B i r) := le_of_not_gt (fun h => no ⟨i,h⟩)
        obtain ⟨t,ht,a,b⟩ := (mixedEnds _ _ _ (pa i l) (pb i r) pe).mpr le
        refine ⟨t,?_⟩; intro x eq; have mem : x∈s := mem_filter.mpr ⟨mem_univ _,eq⟩
        exact ⟨ht,(mul_le_mul_of_nonneg_right (left i (s.min'_le _ mem)) ht.1).trans a,
          (mul_le_mul_of_nonneg_right (right i (s.le_max' _ mem)) (sub_nonneg.mpr ht.2)).trans b⟩
      · exact ⟨0,fun x eq => (live ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩⟩).elim⟩
    choose g hg using choice; exact ⟨f,fun _ _ h => sorted h,g,fun i x => hg i _ x rfl⟩
  refine ⟨⟨?_,fun h => (construct h).elim fun f hf => ⟨f,hf.2⟩⟩,construct⟩
  rintro ⟨f,g,valid⟩ s distinct
  have diff x y (hx : x∈s) (hy : y∈s) (lt : x<y) : f x≠f y := by
    intro same; obtain ⟨i,h⟩ := distinct x hx y hy lt; have l := valid i x; have r := valid i y
    rw [same] at l; exact h.not_ge ((mixedEnds _ _ _ (pa i x) (pb i y) pe).mp ⟨_,l.1,l.2.1,r.2.2⟩)
  have inj : Set.InjOn f s := by
    intro x hx y hy same; rcases lt_trichotomy x y with lt|eq|gt
    · exact (diff _ _ hx hy lt same).elim
    · exact eq
    · exact (diff _ _ hy hx gt same.symm).elim
  simpa using card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) inj

end MathlibExt.Probability
