/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-! # A common outward normal form under sparse fleet seek-sum observations -/

@[expose] public section
namespace SeekSpread
open Finset

/-- **A gap ledger lists the number of tape heads to the left of each successive edge.**
The entries are nondecreasing integers from zero through the total population. Differences
are cell multiplicities, so several heads may coincide. The first and last values refer to
the two extreme edges of this gap; its width is one more than the natural parameter $d$.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies integer tape positions. The fleet ledger is local. Defined here. -/
def legal (k : ℕ) {d : ℕ} (f : Fin (d + 1) → ℤ) := Monotone f ∧ ∀ i, 0 ≤ f i ∧ f i ≤ k

/-- **An elementary outward move changes two cumulative counts in the same unsampled gap.**
Choose two distinct edges in left-to-right order. Raise the earlier cumulative count by one
and lower the later count by one, keeping a legal ledger. In physical coordinates these are
one head moved left across the first edge and one moved right across the second. No sampled
anchor is strictly inside this gap, so all sampled seek bills are unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unit tape steps. The two-head outward edit is local. Defined here. -/
def move {d : ℕ} (k : ℕ) (f g : Fin (d + 1) → ℤ) := legal k g ∧
  ∃ i j, i < j ∧ ∀ t, g t = f t + (if t = i then 1 else 0) - (if t = j then 1 else 0)

private theorem linear {d : ℕ} (w f g : Fin (d + 1) → ℤ) {i j : Fin (d + 1)}
    (eq : ∀ t, g t = f t + (if t = i then 1 else 0) - (if t = j then 1 else 0)) :
    (∑ t, w t * g t) = (∑ t, w t * f t) + w i - w j := by
  simp_rw [eq,mul_sub,mul_add,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_add_distrib]; simp

private def flat {d : ℕ} (f : Fin (d + 1) → ℤ) := ∀ i j, f j ≤ f i + 1

private theorem squeeze {d : ℕ} {k : ℕ} (f : Fin (d + 1) → ℤ) (ok : legal k f) (bad : ¬flat f) :
    ∃ g, move k f g ∧
      f 0 ≤ g 0 ∧ g (Fin.last d) ≤ f (Fin.last d) := by
  classical
  let a:=f 0; let b:=f (Fin.last d)
  have lo t : a ≤ f t := ok.1 (Fin.zero_le t); have hi t : f t ≤ b := ok.1 (Fin.le_last t)
  have gap : a + 1 < b := by by_contra! h; apply bad; intro i j; have x:=lo i; have y:=hi j; omega
  let U:=univ.filter (fun i => f i = a); let V:=univ.filter (fun i => f i = b)
  have nu : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have nv : V.Nonempty := ⟨Fin.last d,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let i:=U.max' nu; let j:=V.min' nv
  have fi : f i = a := (mem_filter.mp (max'_mem U nu)).2
  have fj : f j = b := (mem_filter.mp (min'_mem V nv)).2
  have ij : i < j := by by_contra! z; have h:=ok.1 z; omega
  have after t (lt : i < t) : a < f t := lt_of_le_of_ne (lo t) (fun eq =>
    lt.not_ge (le_max' U t (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)))
  have bef t (lt : t < j) : f t < b := lt_of_le_of_ne (hi t) (fun eq =>
    lt.not_ge (min'_le V t (mem_filter.mpr ⟨mem_univ _,eq⟩)))
  let g:=fun t => f t + (if t = i then 1 else 0) - (if t = j then 1 else 0)
  have inside t : a ≤ g t ∧ g t ≤ b := by
    have l:=lo t; have h:=hi t;
    by_cases a' : t = i <;> by_cases b' : t = j <;> simp only [g,a',b',↓reduceIte] <;> grind
  have mon : Monotone g := by
    intro x y le; rcases eq_or_lt_of_le le with rfl|lt; · rfl
    have h:=ok.1 lt.le
    by_cases xi : x = i <;> by_cases xj : x = j <;> by_cases yi : y = i <;> by_cases yj : y = j <;>
      simp only [g,xi,xj,yi,yj,↓reduceIte] <;> grind
  have ka:=(ok.2 0).1; have kb:=(ok.2 (Fin.last d)).2
  exact ⟨g,⟨⟨mon,fun t => ⟨ka.trans (inside t).1,(inside t).2.trans kb⟩⟩,i,j,ij,fun _ => rfl⟩,
    (inside 0).1,(inside _).2⟩

private theorem walk {d m : ℕ} {f g : Fin (d + 1) → ℤ} (path : Relation.ReflTransGen (move m) f g) :
    (∑ i, f i) = (∑ i, g i) ∧
      (∀ w : Fin (d + 1) → ℤ, Monotone w → (∑ i, w i * g i) ≤ ∑ i, w i * f i) ∧
    (f ≠ g → ∀ w : Fin (d + 1) → ℤ, StrictMono w → (∑ i, w i * g i) < ∑ i, w i * f i) := by
  induction path with
  | refl => exact ⟨rfl,fun _ _ => le_rfl,fun ne => (ne rfl).elim⟩
  | @tail u v _ mv ih =>
    obtain ⟨_,i,j,ij,eq⟩:=mv; have mass:=linear (fun _ => 1) u v eq
    simp only [one_mul,add_sub_cancel_right] at mass
    refine ⟨ih.1.trans mass.symm,fun w mon => ?_,fun _ w mon => ?_⟩
    · have h:=linear w u v eq; have m:=mon ij.le; have old:=ih.2.1 w mon; omega
    · have h:=linear w u v eq; have m:=mon ij; have old:=ih.2.1 w mon.monotone; omega

private theorem normal {d m : ℕ} (f : Fin (d + 1) → ℤ) (ok : legal m f) :
    ∃ g, legal m g ∧ flat g ∧ Relation.ReflTransGen (move m) f g ∧
      f 0 ≤ g 0 ∧ g (Fin.last d) ≤ f (Fin.last d) := by
  classical
  let cost := fun g : Fin (d + 1) → ℤ => (∑ t, (t.val:ℤ) * g t).toNat
  generalize h : cost f = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases done : flat f; · exact ⟨f,ok,done,.refl,le_rfl,le_rfl⟩
    obtain ⟨g,mv,l,u⟩:=squeeze f ok done
    have z : cost g < n := by
      obtain ⟨i,j,ij,e⟩:=mv.2; let w:=fun t : Fin (d + 1) => (t.val:ℤ)
      have change':=linear w f g e
      have gt : w i < w j := by dsimp only [w]; exact_mod_cast (show i.val < j.val from ij)
      have nn : 0 ≤ ∑ t, w t * g t := sum_nonneg
        (fun i _ => mul_nonneg (Int.natCast_nonneg _) (mv.1.2 i).1)
      dsimp only [w] at *; dsimp only [cost] at *; omega
    obtain ⟨v,okv,flatv,path,lo,hi⟩:=ih _ z g mv.1 rfl
    exact ⟨v,okv,flatv,.head mv path,l.trans lo,hi.trans u⟩

private theorem uniqueGap {d : ℕ} (f g : Fin (d + 1) → ℤ) (fm : Monotone f) (gm : Monotone g)
    (ff : flat f) (fg : flat g) (eq : ∑ i, f i = ∑ i, g i) : f = g := by
  classical
  have nc : ¬(∃ i, f i < g i) ∨ ¬(∃ j,g j < f j) := by
    by_contra! no; obtain ⟨⟨i,x⟩,j,y⟩:=no
    rcases le_total i j with le|le
    · have a:=gm le; have b:=ff i j; omega
    · have a:=fm le; have b:=fg j i; omega
  have one (f g : Fin (d + 1) → ℤ) (ord : ∀ i, f i ≤ g i) (eq : ∑ i, f i = ∑ i, g i) : f = g := by
    funext i; by_contra! ne
    have smaller:=sum_lt_sum (s:=univ) (fun i _ => ord i)
      ⟨i,mem_univ _,lt_of_le_of_ne (ord i) ne⟩; omega
  rcases nc with l|r
  · exact (one g f (fun i => le_of_not_gt (fun e => l ⟨i,e⟩)) eq.symm).symm
  · exact one f g (fun i => le_of_not_gt (fun e => r ⟨i,e⟩)) eq

/-- **Every feasible sparse seek-sum fiber has one common maximizing fleet for convex tariffs.**
A finite tape is divided by sampled anchor cells into nonempty gaps. The population is known.
Use the cumulative number of heads on the left of each edge as the fleet ledger, nondecreasing
inside and across gaps and bounded between zero and the population. In each gap the difference
between the two anchor seek bills is the sum of twice its edge counts minus the population
per edge. Assume these differences have at least one fitting ledger. There is a unique fitting
ledger with range at most one inside each gap. From every fit it is reachable by outward
edits within the separate gaps. Its negative edge-slope bill dominates that of every other
fit for every nondecreasing marginal tariff on each gap, strictly on a changed gap if the
marginal tariff is strictly increasing. Endpoint constants do not affect the comparison.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape cells. The sparse seek normal form and attainable moves are local. Proved here. -/
theorem spread {J : Type*} [LinearOrder J] (d : J → ℕ) (k : ℕ) (bill : J → ℤ) :
    let fits := fun f : (j : J) → Fin (d j + 1) → ℤ => (∀ j, legal k (f j)) ∧
      (∀ j l, j < l → f j (Fin.last (d j)) ≤ f l 0) ∧
        ∀ j, (∑ i, 2 * f j i) - (d j + 1:ℕ) * k = bill j
    (∃ f, fits f) → ∃! g, (fits g ∧ ∀ j i t, g j t ≤ g j i + 1) ∧
      ∀ f, fits f → ∀ j, Relation.ReflTransGen (move k) (f j) (g j) ∧
        (∀ w, Monotone w → -(∑ i, w i * f j i) ≤ -(∑ i, w i * g j i)) ∧
        (f j ≠ g j → ∀ w, StrictMono w → -(∑ i, w i * f j i) < -(∑ i, w i * g j i)) := by
  intro fits ⟨seed,ok⟩
  have sums {f g} (x : fits f) (y : fits g) (j : J) : ∑ i, f j i = ∑ i, g j i := by
    have p:=x.2.2 j; have q:=y.2.2 j; rw [←mul_sum] at p q; linarith
  choose g good fl path lo hi using fun j => normal (seed j) (ok.1 j)
  have fitsG : fits g := by
    refine ⟨good,fun j l lt => (hi j).trans ((ok.2.1 j l lt).trans (lo l)),fun j => ?_⟩
    have a:=(walk (path j)).1; have b:=ok.2.2 j; rwa [←mul_sum,←a,mul_sum]
  refine ⟨g,⟨⟨fitsG,fl⟩,?_⟩,?_⟩
  · intro f v j; obtain ⟨t,ot,ft,steps,_,_⟩:=normal (f j) (v.1 j)
    have pm:=(walk steps).1
    have eq:=uniqueGap t (g j) ot.1 (good j).1 ft (fl j)
      (pm.symm.trans (sums v fitsG j)); subst t
    exact ⟨steps,fun w m => neg_le_neg ((walk steps).2.1 w m),
      fun ne w sm => neg_lt_neg ((walk steps).2.2 ne w sm)⟩
  · rintro t ⟨⟨ft,bal⟩,_⟩; funext j
    exact uniqueGap _ _ (ft.1 j).1 (good j).1 (bal j) (fl j) (sums ft fitsG j)


private def level (d : ℕ) (base : ℤ) (r : ℕ) (i : Fin (d + 1)) :=
  base + if d + 1 ≤ i.val + r then 1 else 0

private theorem profile (d r : ℕ) (base : ℤ) (short : r < d + 1) :
    (∑ i, level d base r i) = (d + 1:ℕ) * base + r := by
  classical
  have size : (univ.filter (fun i : Fin (d + 1) => d + 1 ≤ i.val + r)).card = r := by
    by_cases z : r = 0
    · subst r; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro i hi; have b:=(mem_filter.mp hi).2; omega
    · let b : Fin (d + 1) := ⟨d + 1-r,by omega⟩
      have cut : (univ.filter (fun i : Fin (d + 1) => d + 1 ≤ i.val + r)) = Ici b := by
        ext i; simp only [mem_filter,mem_univ,true_and,mem_Ici]; change _ ↔ d + 1-r ≤ i.val; omega
      rw [cut,Fin.card_Ici]; dsimp only [b]; omega
  simp only [level,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole,size]

/-- **Rounded edge populations decide joint feasibility of the sampled seek differences.**
Take ordered nonempty gaps between sampled tape origins, a known natural head population, and
a signed integer seek difference for each gap. A feasible cumulative fleet ledger is bounded
between zero and the population, is nondecreasing across every edge, and has the prescribed
difference in each gap. This is possible exactly when each adjusted bill is twice a gap width
times an integer base plus twice a remainder strictly smaller than the width. The base must
be nonnegative and the base plus one for a nonzero remainder must fit the population. That
upper level in an earlier gap cannot exceed the base in a later one. Integer offsets common
to the sampled bills are not observed here.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies integer positions. The coupled arithmetic test is local. Proved here. -/
theorem test {J : Type*} [LinearOrder J] (d : J → ℕ) (k : ℕ) (bill : J → ℤ) :
    (∃ f : (j : J) → Fin (d j + 1) → ℤ, (∀ j, legal k (f j)) ∧
      (∀ j l, j < l → f j (Fin.last (d j)) ≤ f l 0) ∧
        ∀ j, (∑ i, 2 * f j i)-(d j + 1:ℕ) * k = bill j) ↔
    ∃ (b : J → ℤ) (r : J → ℕ),
      (∀ j, r j < d j + 1 ∧ 0 ≤ b j ∧ b j + (if r j = 0 then 0 else 1) ≤ k ∧
      2 * ((d j + 1:ℕ) * b j + r j) = bill j + (d j + 1:ℕ) * k) ∧
      ∀ i j, i < j → b i + (if r i = 0 then 0 else 1) ≤ b j := by
  classical
  constructor
  · intro existsF; obtain ⟨g,⟨⟨fit,gf⟩,_⟩,_⟩:=spread d k bill existsF
    let b:=fun j => g j 0
    let R:=fun j => univ.filter (fun i => g j i ≠ b j)
    let r:=fun j => (R j).card
    have last (j) : g j (Fin.last (d j)) = b j + (if r j = 0 then 0 else 1) := by
      have top:=gf j 0 (Fin.last (d j)); have bot:=(fit.1 j).1 (Fin.zero_le (Fin.last _))
      by_cases z : r j = 0
      · have empty:=card_eq_zero.mp z
        have no : Fin.last (d j) ∉ R j := by rw [empty]; simp
        simpa [R,z] using no
      · have ne:=card_pos.mp (show 0 < (R j).card by change 0 < r j; omega)
        obtain ⟨i,hi⟩:=ne; have different:= (mem_filter.mp hi).2
        have le:=(fit.1 j).1 (Fin.le_last i); have low:=(fit.1 j).1 (Fin.zero_le i)
        change g j i ≠ g j 0 at different; dsimp only [b]; rw [ite_eq_right z]; omega
    refine ⟨b,r,fun j => ⟨?_,(fit.1 j).2 0 |>.1,?_,?_⟩,fun i j ij => (last i) ▸ fit.2.1 i j ij⟩
    · have zero : (0 : Fin (d j + 1)) ∉ R j := by simp [R,b]
      have lt:=card_lt_card ((ssubset_iff_of_subset (subset_univ (R j))).mpr ⟨0,mem_univ _,zero⟩)
      simpa only [card_univ,Fintype.card_fin] using lt
    · rw [←last]; exact ((fit.1 j).2 _).2
    · have form (i) : g j i = b j + (if g j i ≠ b j then 1 else 0) := by
        have low:=(fit.1 j).1 (Fin.zero_le i); have high:=gf j 0 i
        dsimp only [b]; split_ifs <;> omega
      have totals : (∑ i, g j i) = (d j + 1:ℕ) * b j + r j := by
        calc
          _ = ∑ i : Fin (d j + 1), (b j + (if g j i ≠ b j then 1 else 0)) :=
            sum_congr rfl (fun i _ => form i)
          _ = _ := by simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
            nsmul_eq_mul,sum_boole]; rfl
      have z:=fit.2.2 j; rw [←mul_sum,totals] at z; linarith
  · rintro ⟨b,r,ok,link⟩; let f:=fun j => level (d j) (b j) (r j)
    have one j (i : Fin (d j + 1)) : b j ≤ f j i ∧ f j i ≤ b j + (if r j = 0 then 0 else 1) := by
      dsimp only [f,level]; split_ifs <;> omega
    refine ⟨f,fun j => ⟨?_,fun i => ⟨(ok j).2.1.trans (one j i).1,(one j i).2.trans (ok j).2.2.1⟩⟩,
      fun i j h => (one i _).2.trans ((link i j h).trans (one j _).1),?_⟩
    · intro x y le; dsimp only [f,level]; split_ifs <;> omega
    · intro j; change (∑ i, 2 * level (d j) (b j) (r j) i)-_= _
      rw [←mul_sum,profile _ _ _ (ok j).1]; linarith only [(ok j).2.2.2]

end SeekSpread
