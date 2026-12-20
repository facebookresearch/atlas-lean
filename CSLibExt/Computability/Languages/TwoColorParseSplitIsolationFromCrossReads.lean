/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Mixed parse splits from a cross-color distance table with leaf fees -/

@[expose] public section
namespace CrossSplit
open Finset Cslib.Bioinformatics.Phylogenetics
variable {I : Type} [Fintype I] [DecidableEq I]

/-- **A cross-color distance bill counts separating branches and both terminal charges.**
A finite roster of named leaves has a family of split sides with rational length contributions.
If both sides of a split are listed, their contributions add. The row and column charges may
be arbitrary rationals. Only bills from a red row to a blue column are needed in the result.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse branch structure. The colored distance survey is local. Defined here. -/
def bill (F : Finset (Finset I)) (w : Finset I → ℚ) (row col : I → ℚ) (a b : I) :=
  row a + col b+∑ X ∈ F, if (a ∈ X ↔ b ∈ X) then 0 else w X

/-- The subset form of `Splits.Compatible` used in the proofs below. -/
private theorem subsets_iff {X Y : Finset I} :
    Splits.Compatible X Y ↔ X ⊆ Y ∨ X ⊆ Yᶜ ∨ Xᶜ ⊆ Y ∨ Xᶜ ⊆ Yᶜ := by
  unfold Splits.Compatible
  simp only [← subset_compl_iff_disjoint_right, compl_compl]
  tauto

private theorem subsets {X Y : Finset I} (h : Splits.Compatible X Y) :
    X ⊆ Y ∨ X ⊆ Yᶜ ∨ Xᶜ ⊆ Y ∨ Xᶜ ⊆ Yᶜ := subsets_iff.mp h

private abbrev joins (X : Finset I) (a b c d : I) := a ∈ X ∧ b ∈ X ∧ c ∉ X ∧ d ∉ X
private def delta (X : Finset I) (a b c d : I) : ℚ :=
  (if (a ∈ X ↔ d ∈ X) then 0 else 1) + (if (c ∈ X ↔ b ∈ X) then 0 else 1)-
    (if (a ∈ X ↔ b ∈ X) then 0 else 1) - (if (c ∈ X ↔ d ∈ X) then 0 else 1)

omit [Fintype I] in
private theorem expand (F : Finset (Finset I)) (w : Finset I → ℚ) (r s : I → ℚ) (a b c d : I) :
    bill F w r s a d + bill F w r s c b - bill F w r s a b - bill F w r s c d =
      ∑ X ∈ F, w X * delta X a b c d := by
  simp only [bill]
  simp only [delta,mul_sub,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_sub_distrib]; ring

private theorem nonpos (X : Finset I) (a b c d : I) (l : ¬joins X a b c d) (r : ¬joins Xᶜ a b c d) :
    delta X a b c d ≤ 0 := by
  simp only [joins,mem_compl,not_not] at l r; unfold delta
  by_cases a ∈ X <;> by_cases b ∈ X <;> by_cases c ∈ X <;> by_cases d ∈ X <;> simp_all

private theorem nonneg {X A : Finset I} (ok : Splits.Compatible X A) {a b c d : I}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) : 0 ≤ delta X a b c d := by
  rcases subsets ok with h|h|h|h
  · have u : c ∉ X := fun cc => hc (h cc); have v : d ∉ X := fun dd => hd (h dd)
    by_cases a ∈ X <;> by_cases b ∈ X <;> simp_all [delta]
  · have u : a ∉ X := fun aa => (mem_compl.mp (h aa)) ha
    have v : b ∉ X := fun bb => (mem_compl.mp (h bb)) hb
    by_cases c ∈ X <;> by_cases d ∈ X <;>
            simp_all [delta]
  · have u : c ∈ X := by by_contra cc; exact hc (h (mem_compl.mpr cc))
    have v : d ∈ X := by by_contra dd; exact hd (h (mem_compl.mpr dd))
    by_cases a ∈ X <;> by_cases b ∈ X <;> simp_all [delta]
  · have u:=compl_subset_compl.mp h ha; have v:=compl_subset_compl.mp h hb
    by_cases c ∈ X <;> by_cases d ∈ X <;>
            simp_all [delta]

private def mixed (red : I → Bool) (A : Finset I) :=
  ∃ a ∈ A, ∃ b ∈ A, red a = true ∧ red b = false

private theorem anchorPair (red : I → Bool) (A : Finset I) (mix : mixed red A) (out : Aᶜ.Nonempty)
    (F : Finset (Finset I)) (lam : ∀ X ∈ F, ∀ Y ∈ F, Splits.Compatible X Y) :
    ∃ a ∈ A, ∃ b ∈ A, red a = true ∧ red b = false ∧
      ∀ X ∈ F, X ⊂ A → ¬(a ∈ X ∧ b ∈ X) := by
  classical
  obtain ⟨a,ha,b,hb,ra,rb⟩:=mix
  let M:=F.filter (fun X => X ⊂ A ∧ a ∈ X ∧ b ∈ X)
  by_cases yes : M.Nonempty
  · obtain ⟨X,xx,maxi⟩:=exists_max_image M Finset.card yes
    obtain ⟨xf,xs,ax,bx⟩:=mem_filter.mp xx; obtain ⟨y,ya,yx⟩:=exists_of_ssubset xs
    have separate {u} (ux : u ∈ X) {Z} (zf : Z ∈ F) (zs : Z ⊂ A) (uz : u ∈ Z)
        (yz : y ∈ Z) : False := by
      have cuts:=subsets (lam X xf Z zf)
      rcases cuts with le|apart|cover|rev
      · have lt:=card_lt_card ((ssubset_iff_of_subset le).mpr ⟨y,yz,yx⟩)
        have q:=maxi Z (mem_filter.mpr ⟨zf,zs,le ax,le bx⟩); omega
      · exact (mem_compl.mp (apart ux)) uz
      · obtain ⟨p,pp⟩:=out; have no:=mem_compl.mp pp
        exact no (zs.le (cover (mem_compl.mpr (fun px => no (xs.le px)))))
      · exact yx (compl_subset_compl.mp rev yz)
    cases ry : red y
    · exact ⟨a,ha,y,ya,ra,ry,fun Z zf zs h => separate ax zf zs h.1 h.2⟩
    · exact ⟨y,ya,b,hb,ry,rb,fun Z zf zs h => separate bx zf zs h.2 h.1⟩
  · exact ⟨a,ha,b,hb,ra,rb,fun X xf xs h => yes ⟨X,mem_filter.mpr ⟨xf,xs,h⟩⟩⟩

private theorem separated (red : I → Bool) {A X : Finset I} (mix : mixed red A)
    (left : ¬A ⊆ X) (right : ¬A ⊆ Xᶜ) :
    ∃ a ∈ A, ∃ b ∈ A, red a = true ∧ red b = false ∧ ¬(a ∈ X ↔ b ∈ X) := by
  obtain ⟨a,aa,b,bb,ar,br⟩:=mix
  by_cases diff : a ∈ X ↔ b ∈ X
  · obtain ⟨u,hu,uu⟩:=not_subset.mp left; obtain ⟨v,hv,vv⟩:=not_subset.mp right
    have vin : v ∈ X := by simpa using vv
    by_cases inside : a ∈ X
    · cases c : red u
      · exact ⟨a,aa,u,hu,ar,c,by tauto⟩
      · exact ⟨u,hu,b,bb,c,br,by tauto⟩
    · cases c : red v
      · exact ⟨a,aa,v,hv,ar,c,by tauto⟩
      · exact ⟨v,hv,b,bb,c,br,by tauto⟩
  · exact ⟨a,aa,b,bb,ar,br,diff⟩

private theorem upper (F : Finset (Finset I)) (sym : ∀ X ∈ F, Xᶜ ∈ F)
    (ok : ∀ X ∈ F, ∀ Y ∈ F, Splits.Compatible X Y) (A : Finset I) (red : I → Bool)
    (ma : mixed red A) (mb : mixed red Aᶜ) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ,
      red a = true ∧ red b = false ∧ red c = true ∧ red d = false ∧
      ∀ X ∈ F, X ≠ A → X ≠ Aᶜ → delta X a b c d ≤ 0 := by
  classical
  by_cases all : ∀ X ∈ F, Splits.Compatible X A
  · obtain ⟨a,aa,b,bb,ar,br,inside⟩:=anchorPair red A ma (by obtain ⟨i,h,_⟩:=mb; exact ⟨i,h⟩) F ok
    obtain ⟨c,cc,d,dd,cr,dr,outside⟩:=anchorPair red Aᶜ mb
      (by obtain ⟨i,h,_⟩:=ma; exact ⟨i,by simpa using h⟩) F ok
    have no X (xf : X ∈ F) (xa : X ≠ A) (xb : X ≠ Aᶜ) : ¬joins X a b c d := by
      rintro ⟨ax,bx,cx,dx⟩; rcases subsets (all X xf) with h|h|h|h
      · exact inside _ xf (Finset.ssubset_iff_subset_ne.mpr ⟨h,xa⟩) ⟨ax,bx⟩
      · exact (mem_compl.mp (h ax)) aa
      · exact (mem_compl.mp cc) (h (mem_compl.mpr cx))
      · apply outside Xᶜ (sym _ xf)
          (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun e => xa (compl_injective e)⟩)
        exact ⟨mem_compl.mpr cx,mem_compl.mpr dx⟩
    exact ⟨a,aa,b,bb,c,cc,d,dd,ar,br,cr,dr,fun X xf xa xb => nonpos _ _ _ _ _ (no _ xf xa xb)
      (no _ (sym _ xf) (fun e => xb (by simpa using congrArg Compl.compl e))
        (fun e => xa (compl_injective e)))⟩
  · push Not at all; obtain ⟨X,xf,cut'⟩:=all
    have cut : ¬(X ⊆ A ∨ X ⊆ Aᶜ ∨ Xᶜ ⊆ A ∨ Xᶜ ⊆ Aᶜ) := fun h => cut' (subsets_iff.mpr h)
    have h1 : ¬A ⊆ X := fun e => cut (.inr (.inr (.inr (compl_subset_compl.mpr e))))
    have h2 : ¬A ⊆ Xᶜ := fun e => cut (.inr (.inl (by
      intro i hi; apply mem_compl.mpr; intro ia; exact (mem_compl.mp (e ia)) hi)))
    obtain ⟨a,aa,b,bb,ar,br,ab⟩:=separated red ma h1 h2
    have h3 : ¬Aᶜ ⊆ X := fun e => cut (.inr (.inr (.inl (by
      intro i hi; by_contra no; exact (mem_compl.mp hi) (e (mem_compl.mpr no))))))
    have h4 : ¬Aᶜ ⊆ Xᶜ := fun e => cut (.inl (compl_subset_compl.mp e))
    obtain ⟨c,cc,d,dd,cr,dr,cd⟩:=separated red mb h3 h4
    have no Y (yf : Y ∈ F) : ¬joins Y a b c d := by
      rintro ⟨ay,by',cy,dy⟩; rcases subsets (ok Y yf X xf) with h|h|h|h
      · exact ab (iff_of_true (h ay) (h by'))
      · exact ab (iff_of_false (mem_compl.mp (h ay)) (mem_compl.mp (h by')))
      · exact cd (iff_of_true (h (mem_compl.mpr cy)) (h (mem_compl.mpr dy)))
      · exact cd (iff_of_false (mem_compl.mp (h (mem_compl.mpr cy)))
          (mem_compl.mp (h (mem_compl.mpr dy))))
    exact ⟨a,aa,b,bb,c,cc,d,dd,ar,br,cr,dr,fun Y h _ _ =>
      nonpos _ _ _ _ _ (no _ h) (no _ (sym _ h))⟩

/-- **A mixed split's aggregate length is recovered from cross-color bills alone.**
A finite leaf roster has two colors. The finite collection of split sides is closed under
complement and pairwise compatible; all side weights are nonnegative rationals and may be
zero. Row and column fees are arbitrary. Each side of the proposed split contains both a red
and a blue leaf. Choose one red and one blue from each side. The least nonnegative part of
the crossed-minus-uncrossed sum of their four observed cross-color bills is exactly twice the
weight on the two orientations of the proposed split, or zero if absent. Neither same-color
distances nor the tree's branching order enter the observation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse structure. The cross-color isolation criterion is local. Proved here. -/
theorem isolate (F : Finset (Finset I)) (w : Finset I → ℚ) (row col : I → ℚ) (red : I → Bool)
    (sym : ∀ X ∈ F, Xᶜ ∈ F) (ok : ∀ X ∈ F, ∀ Y ∈ F, Splits.Compatible X Y)
    (pos : ∀ X ∈ F, 0 ≤ w X)
    (A : Finset I) (ma : ∃ a ∈ A, ∃ b ∈ A, red a = true ∧ red b = false)
    (mb : ∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ, red c = true ∧ red d = false) :
    let read:=bill F w row col
    let value:=fun a b c d => max 0 (read a d + read c b - read a b - read c d)
    IsLeast {v | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ,
      red a = true ∧ red b = false ∧ red c = true ∧ red d = false ∧
        v = value a b c d}
      (∑ X ∈ F, if X = A ∨ X = Aᶜ then 2 * w X else 0) := by
  classical
  intro read value
  let price:=fun X => if X = A ∨ X = Aᶜ then 2 * w X else 0
  have low {a b c d : I} (aa : a ∈ A) (bb : b ∈ A) (cc : c ∈ Aᶜ) (dd : d ∈ Aᶜ) :
      (∑ X ∈ F,price X) ≤ value a b c d := by
    by_cases has : A ∈ F
    · refine le_trans (sum_le_sum (fun X h => ?_))
        (le_max_right 0 (∑ X ∈ F,w X * delta X a b c d)) |>.trans_eq ?_
      · dsimp [price]; split_ifs with e
        · rcases e with rfl|rfl <;> simp_all [delta,mem_compl,mul_comm] <;> norm_num
        · exact mul_nonneg (pos _ h) (nonneg (ok X h A has) aa bb
          (mem_compl.mp cc) (mem_compl.mp dd))
      · simp only [value,read,expand]
    · have zero : ∀ X ∈ F,price X = 0 := by
        intro X h; dsimp [price]; split_ifs with e
        · rcases e with rfl|rfl
          · exact False.elim (has h)
          · exact False.elim (has (by simpa using sym _ h))
        · rfl
      rw [sum_eq_zero zero]; exact le_max_left ..
  obtain ⟨a,aa,b,bb,c,cc,d,dd,ra,rb,rc,rd,no⟩:=upper F sym ok A red ma mb
  have high : ∑ X ∈ F,w X * delta X a b c d ≤ ∑ X ∈ F,price X := by
    apply sum_le_sum; intro X xf; dsimp only [price]; split_ifs with yes
    · rcases yes with rfl|rfl <;> simp_all [delta,mem_compl,mul_comm] <;> norm_num
    · exact mul_nonpos_of_nonneg_of_nonpos (pos X xf)
        (no X xf (fun e => yes (.inl e)) (fun e => yes (.inr e)))
  have positive : 0 ≤ ∑ X ∈ F,price X := sum_nonneg (fun X h => by
    dsimp [price]; split_ifs <;> first | positivity | exact mul_nonneg (by norm_num) (pos _ h))
  constructor
  · exact ⟨a,aa,b,bb,c,cc,d,dd,ra,rb,rc,rd,le_antisymm (low aa bb cc dd)
      (by simpa [value,read,expand] using max_le positive high)⟩
  · rintro _ ⟨i,hi,j,hj,k,hk,l,hl,_,_,_,_,rfl⟩; exact low hi hj hk hl


private def mixedWeight (F : Finset (Finset I)) (w : Finset I → ℚ) (A : Finset I) :=
  ∑ X ∈ F, if X = A ∨ X = Aᶜ then w X else 0

private theorem sides (F : Finset (Finset I)) (w : Finset I → ℚ) (A : Finset I) (ne : A ≠ Aᶜ) :
    mixedWeight F w A = (if A ∈ F then w A else 0) + (if Aᶜ ∈ F then w Aᶜ else 0) := by
  unfold mixedWeight; rw [←sum_ite_eq',←sum_ite_eq']; apply Eq.trans _ (sum_add_distrib ..)
  apply sum_congr rfl; intro x _; by_cases a : x = A <;> by_cases b : x = Aᶜ <;> simp_all

private theorem mixedDelta (red : I → Bool) (X : Finset I) (a b c d : I)
    (ra : red a = true) (bb : red b = false) (rc : red c = true) (bd : red d = false)
    (live : delta X a b c d ≠ 0) : mixed red X ∧ mixed red Xᶜ := by
  by_cases ax : a ∈ X <;> by_cases bx : b ∈ X <;> by_cases cx : c ∈ X <;> by_cases dx : d ∈ X <;>
    norm_num [delta,ax,bx,cx,dx] at live
  all_goals constructor <;> first
    | exact ⟨a,ax,b,bx,ra,bb⟩ | exact ⟨a,ax,d,dx,ra,bd⟩
    | exact ⟨c,cx,b,bx,rc,bb⟩ | exact ⟨c,cx,d,dx,rc,bd⟩
    | exact ⟨a,mem_compl.mpr ax,b,mem_compl.mpr bx,ra,bb⟩
    | exact ⟨a,mem_compl.mpr ax,d,mem_compl.mpr dx,ra,bd⟩
    | exact ⟨c,mem_compl.mpr cx,b,mem_compl.mpr bx,rc,bb⟩
    | exact ⟨c,mem_compl.mpr cx,d,mem_compl.mpr dx,rc,bd⟩

/-- **Mixed split lengths classify all cross-color distance tables up to terminal fees.**
There are both red and blue leaves on the same finite roster. Two finite complement-closed
families of pairwise compatible splits may have different branching structures and arbitrary
nonnegative rational side lengths. Their tables of red-to-blue distances agree after refitting
row and column fees exactly when the aggregate length of every split with both colors on both
sides agrees. Both orientations contribute to that length. In particular the lengths carried
only by monochrome-sided splits cannot be identified from these cross-color measurements.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse trees. The unknown-hierarchy fee equivalence is local. Proved here. -/
theorem fibers (F G : Finset (Finset I)) (v w : Finset I → ℚ) (red : I → Bool)
    (sf : ∀ X ∈ F, Xᶜ ∈ F) (sg : ∀ X ∈ G, Xᶜ ∈ G)
    (cf : ∀ X ∈ F, ∀ Y ∈ F, Splits.Compatible X Y)
    (cg : ∀ X ∈ G, ∀ Y ∈ G, Splits.Compatible X Y)
    (pf : ∀ X ∈ F, 0 ≤ v X) (pg : ∀ X ∈ G, 0 ≤ w X)
    (r b : I) (rr : red r = true) (bb : red b = false) :
    (∃ row col : I → ℚ, ∀ a d, red a = true → red d = false →
      bill F v (fun _ => 0) (fun _ => 0) a d = bill G w row col a d) ↔
    ∀ A : Finset I, (∃ i ∈ A, ∃ j ∈ A, red i = true ∧ red j = false) →
      (∃ i ∈ Aᶜ, ∃ j ∈ Aᶜ, red i = true ∧ red j = false) →
      (∑ X ∈ F, if X = A ∨ X = Aᶜ then v X else 0) =
        ∑ X ∈ G, if X = A ∨ X = Aᶜ then w X else 0 := by
  classical
  let u:=fun i j => bill F v (fun _ => 0) (fun _ => 0) i j
  let t:=fun i j => bill G w (fun _ => 0) (fun _ => 0) i j
  constructor
  · rintro ⟨row,col,eq⟩ A ma mb
    have f:=isolate F v (fun _ => 0) (fun _ => 0) red sf cf pf A ma mb
    have g:=isolate G w row col red sg cg pg A ma mb
    let v2:=bill G w row col
    have setEq : ∀ a b c d, red a = true → red b = false → red c = true → red d = false →
        u a d + u c b - u a b - u c d = v2 a d + v2 c b - v2 a b - v2 c d := by
      intro a b c d ra rb rc rd; dsimp only [u,v2]
      rw [eq a d ra rd,eq c b rc rb,eq a b ra rb,eq c d rc rd]
    have tr (A1 A2 : ℚ)
        (hf : IsLeast {z | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ,
          red a = true ∧ red b = false ∧ red c = true ∧ red d = false ∧
          z = max 0 (u a d + u c b - u a b - u c d)} A1)
        (hg : IsLeast {z | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ,
          red a = true ∧ red b = false ∧ red c = true ∧ red d = false ∧
          z = max 0 (v2 a d + v2 c b - v2 a b - v2 c d)} A2) : A1 = A2 := by
      apply le_antisymm
      · obtain ⟨a,aa,b,bc,c,cc,d,dd,x,y,z,t,h⟩:=hg.1
        exact hf.2 ⟨a,aa,b,bc,c,cc,d,dd,x,y,z,t,h.trans (congrArg _ (setEq _ _ _ _ x y z t)).symm⟩
      · obtain ⟨a,aa,b,bc,c,cc,d,dd,x,y,z,t,h⟩:=hf.1
        exact hg.2 ⟨a,aa,b,bc,c,cc,d,dd,x,y,z,t,h.trans (congrArg _ (setEq _ _ _ _ x y z t))⟩
    have same:=tr _ _ f g
    have twice (S : Finset (Finset I)) (w : Finset I → ℚ) :
        (∑ X ∈ S, if X = A ∨ X = Aᶜ then 2 * w X else 0) = 2 * mixedWeight S w A := by
      simp [mixedWeight,mul_sum,mul_ite]
    rw [twice,twice] at same; exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) same
  · intro observed
    have diff a d (ra : red a = true) (bd : red d = false) :
        u a d + u r b - u a b - u r d = t a d + t r b - t a b - t r d := by
      have rewriteSum (S : Finset (Finset I)) (l : Finset I → ℚ) :
          (∑ X, mixedWeight S l X *delta X a b r d) = 2 * (∑ X ∈ S,l X * delta X a b r d) := by
        let f:=fun X => (if X ∈ S then l X else 0) * delta X a b r d
        have twin X : delta Xᶜ a b r d = delta X a b r d := by
          by_cases a ∈ X <;> by_cases b ∈ X <;> by_cases r ∈ X <;> by_cases d ∈ X <;>
            simp_all [delta]
        have no (X : Finset I) : X ≠ Xᶜ := by intro e; have p:=Finset.ext_iff.mp e a; simp at p
        have merge X : mixedWeight S l X * delta X a b r d = f X + f Xᶜ := by
          rw [sides S l X (no X)]; simp only [f,twin,add_mul]
        have sumTwin : (∑ X, f Xᶜ) = ∑ X, f X := by
          let e : Finset I ≃ Finset I := ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
          exact Equiv.sum_comp e f
        simp_rw [merge]; rw [sum_add_distrib,sumTwin]; dsimp only [f]
        simp_rw [ite_mul,zero_mul]; rw [←sum_filter]; simp; ring
      have sums :
          (∑ X, mixedWeight F v X * delta X a b r d) =
            ∑ X, mixedWeight G w X * delta X a b r d := by
        apply sum_congr rfl; intro X _; by_cases z : delta X a b r d = 0; · simp [z]
        have m:=mixedDelta red X a b r d ra bb rr bd z
        rw [show mixedWeight F v X = mixedWeight G w X from observed _ m.1 m.2]
      rw [rewriteSum,rewriteSum] at sums; dsimp only [u,t]; rw [expand,expand]; linarith
    let row:=fun i => u i b - t i b
    let col:=fun j => u r j - t r j - (u r b - t r b)
    refine ⟨row,col,?_⟩; intro a d ra bd; have h:=diff a d ra bd
    change u a d= _; have eq : bill G w row col a d = row a + col d + t a d := by simp [bill,t]
    rw [eq]; dsimp only [row,col]; linarith

end CrossSplit
