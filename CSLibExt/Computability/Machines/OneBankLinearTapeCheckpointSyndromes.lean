/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic

/-! # A single binary side bank through all ordered in-place writes -/

@[expose] public section
namespace TapeSyndromes
open Finset

/-- **A cut exposes the required new prefix and the still untouched suffix.**
On a binary tape with $n$ indexed cells, a prescribed additive update is applied in the
original cell order. After the specified number of writes, cells with smaller index contain
their prescribed final values and the remaining cells retain their input values. Only this
mixed tape, not the full past write history, is visible at the cut.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape updates. The mixed-read observable is local. Defined here. -/
def mixed {n : ℕ} (T : (Fin n → ZMod 2) →+ (Fin n → ZMod 2)) (t : ℕ) (x : Fin n → ZMod 2)
    (i : Fin n) := if i.val < t then T x i else x i

/-- **The silent stock is the set of initial tapes producing zero at a checkpoint.**
Over the binary cells, take the entire fiber of the zero mixed tape at the specified cut of
the known additive update. Its cardinal is the number of input alternatives there before any
side bank is consulted, including the zero input.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape configurations. The checkpoint stock is local. Defined here. -/
noncomputable def silent {n : ℕ} (T : (Fin n → ZMod 2) →+ (Fin n → ZMod 2)) (t : ℕ) :=
  (univ : Finset (Fin n → ZMod 2)).filter fun v => mixed T t v = 0

private theorem shadow {n : ℕ} (T : (Fin n → ZMod 2) →+ (Fin n → ZMod 2)) {t : ℕ}
    (i : Fin n) (index : i.val = t) (x : Fin n → ZMod 2) (zero : x i = 0)
    (h : mixed T (t + 1) x = 0) : mixed T t x = 0 := by
  funext j; have atJ:=congrFun h j; dsimp only [mixed,Pi.zero_apply] at *
  by_cases eq : j = i; · subst j; simp [index,zero]
  have ne : j.val ≠ t := fun e => eq (Fin.ext (e.trans index.symm)); split_ifs at * <;> omega

private theorem stockTest {n m : ℕ} (T : (Fin n → ZMod 2) →+ (Fin n → ZMod 2))
    (t : ℕ) (F : (Fin n → ZMod 2) →+ (Fin m → ZMod 2))
    (ok : ∀ x, mixed T t x = 0 → F x = 0 → x = 0) :
    Function.Injective (fun x => (mixed T t x,F x)) := by
  intro x y eq; obtain ⟨a,b⟩:=Prod.mk.inj eq
  have hit:=ok (x - y) (by
    funext i; have e:=congrFun a i; dsimp only [mixed,Pi.zero_apply] at *
    rw [map_sub]; dsimp only [Pi.sub_apply]; split_ifs at * <;> simp_all) (by simp [b])
  exact sub_eq_zero.mp hit

private theorem bump {n m : ℕ} (i : Fin n) (d : Fin m → ZMod 2) :
    ∃ g : (Fin n → ZMod 2) →+ (Fin m → ZMod 2), ∀ x j,g x j = x i * d j := by
  refine ⟨{toFun:=fun x j => x i * d j,map_zero':=by ext; simp,
           map_add':=by intro x y; ext j; simp [add_mul]},fun _ _ => rfl⟩

private theorem assemble {n m : ℕ} (T : (Fin n → ZMod 2) →+ (Fin n → ZMod 2))
    (caps : ∀ t ≤ n, (silent T t).card ≤ Fintype.card (Fin m → ZMod 2)) (t : ℕ) (time : t ≤ n) :
    ∃ F : (Fin n → ZMod 2) →+ (Fin m → ZMod 2),
      ∀ j ≤ t, ∀ x, mixed T j x = 0 → F x = 0 → x = 0 := by
  classical
  induction t with
  | zero =>
    refine ⟨0,?_⟩; intro j h x z _; obtain rfl:=Nat.le_zero.mp h; funext i
    simpa [mixed] using congrFun z i
  | succ t ih =>
    obtain ⟨F,prior⟩:=ih (by omega); let i : Fin n:=⟨t,by omega⟩
    let K:=silent T (t + 1); let C:=K.filter (fun x => x i ≠ 0)
    have null : (0 : Fin n → ZMod 2) ∈ K := by
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; funext j; simp [mixed]
    have strict : C.card < K.card := by
      apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨filter_subset ..,?_⟩
      intro eq; have m0 : (0 : Fin n → ZMod 2) ∈ C := eq ▸ null; simp [C] at m0
    let marks:=C.image (fun x => -(F x))
    have size : marks.card < (univ : Finset (Fin m → ZMod 2)).card := by
      rw [card_univ]
      exact (card_image_le (s:=C) (f:=fun x => -(F x))).trans_lt (strict.trans_le (caps _ time))
    obtain ⟨d,_,free⟩:=exists_mem_notMem_of_card_lt_card size; obtain ⟨g,rule⟩:=bump i d
    let B:=F + g
    have stay {x} (e : x i = 0) : B x = F x := by ext j; simp [B,rule,e]
    have shifted {x} (e : x i ≠ 0) : B x = F x + d := by
      have one : x i = 1 := (show ∀ a : ZMod 2,a ≠ 0 → a = 1 by decide) _ e
      ext j; simp [B,rule,one]
    refine ⟨B,?_⟩; intro j h x invis none
    by_cases early : j ≤ t
    · have bit : x i = 0 := by have e:=congrFun invis i; simpa [mixed,i,not_lt_of_ge early] using e
      exact prior j early _ invis ((stay bit).symm.trans none)
    · have eq : j = t + 1 := by omega
      subst j
      by_cases bit : x i = 0
      · exact prior t le_rfl x (shadow T i rfl x bit invis) ((stay bit).symm.trans none)
      · have same:= (shifted bit).symm.trans none
        have deq : d= -(F x) := eq_neg_of_add_eq_zero_right same
        have inC : x ∈ C := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,invis⟩,bit⟩
        exact False.elim (free (deq ▸ mem_image_of_mem _ inC))

/-- **One fixed linear backup attains all checkpoint cardinality bounds over binary cells.**
Fix the write order on a finite binary tape, an invertible additive target update, and a width
of $m$ persistent backup bits. Every silent checkpoint stock has at most $2^m$ members exactly
when one additive encoder into those same $m$ bits allows every initial tape to be recovered
at every cut. Equivalently any encoder at all can do this: nonlinear backups cannot reduce
the required width. No auxiliary choice depends on the initial word beyond the stored backup.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape writes. The simultaneous binary checkpoint bound is local. Proved here. -/
theorem common (n m : ℕ) (T : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)) :
    let saves := fun (b : (Fin n → ZMod 2) → Fin m → ZMod 2) =>
      ∀ j ≤ n, Function.Injective (fun x => (mixed T.toAddMonoidHom j x,b x))
    ((∀ t ≤ n, (silent T.toAddMonoidHom t).card ≤ 2 ^ m) ↔
      ∃ F : (Fin n → ZMod 2) →+ (Fin m → ZMod 2), saves F) ∧
    ((∃ b, saves b) ↔ (∀ t ≤ n, (silent T.toAddMonoidHom t).card ≤ 2 ^ m)) := by
  classical
  intro saves
  have bound (b) (fit : saves b) (t : ℕ) (h : t ≤ n) :
      (silent T.toAddMonoidHom t).card ≤ 2 ^ m := by
    let K:=silent T.toAddMonoidHom t
    have inj : Set.InjOn b ↑K := by
      intro x hx y hy eq; apply fit t h; have a:=(mem_filter.mp hx).2; have c:=(mem_filter.mp hy).2
      exact Prod.ext (a.trans c.symm) eq
    have le:=card_le_card_of_injOn (s:=K) (t:=univ) b (fun _ _ => mem_univ _) inj
    simpa [K,Fintype.card_pi] using le
  have make (cap : ∀ t ≤ n, (silent T.toAddMonoidHom t).card ≤ 2 ^ m) :
      ∃ F : (Fin n → ZMod 2) →+ (Fin m → ZMod 2), saves F := by
    obtain ⟨F,ok⟩:=assemble (m:=m) T.toAddMonoidHom (fun j h => by simpa using cap j h) n le_rfl
    exact ⟨F,fun t h => stockTest T.toAddMonoidHom t F (ok t h)⟩
  exact ⟨⟨make,fun ⟨F,h⟩ => bound F h⟩,⟨fun ⟨b,h⟩ => bound b h,fun cap =>
    let ⟨F,h⟩:=make cap; ⟨F,h⟩⟩⟩


/-- **An attainable width gives a single-write program using the same side bank.**
Take an invertible binary additive target on a finite indexed tape. Suppose every cut's silent
stock fits the given number of backup bits. One linear backup encoder and one read rule per
write suffice to advance the mixed tape exactly to the next cut, modifying only that cell.
The rule reads the currently visible tape and the same stored bits, not the original input.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies individual tape writes. The program realization is local. Proved here. -/
theorem execute (n m : ℕ) (T : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2))
    (cap : ∀ t ≤ n, (silent T.toAddMonoidHom t).card ≤ 2 ^ m) :
    ∃ (F : (Fin n → ZMod 2) →+ (Fin m → ZMod 2))
      (read : Fin n → (Fin n → ZMod 2) × (Fin m → ZMod 2) → ZMod 2),
      ∀ i x, Function.update (mixed T.toAddMonoidHom i.val x) i
        (read i (mixed T.toAddMonoidHom i.val x,F x)) = mixed T.toAddMonoidHom (i.val + 1) x := by
  classical
  obtain ⟨F,recover⟩:=(common n m T).1.mp cap
  let obs:=fun (i : Fin n) x => (mixed T.toAddMonoidHom i.val x,F x)
  let read:=fun i z => T (Function.invFun (obs i) z) i
  refine ⟨F,read,?_⟩; intro i x; have equal : Function.invFun (obs i) (obs i x) = x :=
    Function.leftInverse_invFun (recover i.val i.isLt.le) x
  funext j; by_cases e : j = i
  · subst j; rw [Function.update_self]
    change T (Function.invFun (obs i) (obs i x)) i = _
    rw [equal]; simp [mixed]
  · rw [Function.update_of_ne e]; have diff : j.val ≠ i.val := fun eq => e (Fin.ext eq)
    dsimp only [mixed]; split_ifs <;> first | rfl | omega

private def mate {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1,by have b:=i.isLt; omega⟩ else ⟨i.val - 1,by omega⟩
private theorem twice {k : ℕ} (i : Fin (2 * k)) : mate (mate i) = i := by
  have step (j : Fin (2 * k)) : (mate j).val = if j.val % 2 = 0 then j.val + 1 else j.val - 1 := by
    unfold mate; split_ifs <;> rfl
  apply Fin.ext; rw [step,step]; split_ifs <;> omega
private def exchange (k : ℕ) : (Fin (2 * k) → ZMod 2) ≃+ (Fin (2 * k) → ZMod 2) where
  toFun x i:=x (mate i)
  invFun x i:=x (mate i)
  left_inv x:=funext (fun i => congrArg x (twice i))
  right_inv x:=funext (fun i => congrArg x (twice i))
  map_add' _ _:=rfl

/-- **One coded bit can replace unboundedly many mandatory raw snapshots.**
For each number $k$ of adjacent cell pairs there is an invertible target on $2k$
binary cells. One parity bit allows every cut to be decoded. Any bank which saves only a
fixed subset of original cell values and also permits decoding at every cut must instead
save at least $k$ cells. The same order and target apply to both encoders, and observations
include all cells already written as well as the still untouched suffix.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered tape cells. The unbounded raw-snapshot separation is local. Proved here. -/
theorem rawGap (k : ℕ) : ∃ T : (Fin (2 * k) → ZMod 2) ≃+ (Fin (2 * k) → ZMod 2),
    (∀ t ≤ 2 * k, Function.Injective (fun x => (mixed T.toAddMonoidHom t x,∑ i, x i))) ∧
    ∀ S : Finset (Fin (2 * k)), (∀ t ≤ 2 * k, Function.Injective
      (fun x => (mixed T.toAddMonoidHom t x,fun i : S => x i.val))) → k ≤ S.card := by
  classical
  let T:=exchange k
  have same (x) i : T x i = x (mate i) := rfl
  refine ⟨T,?_,?_⟩
  · intro t _ x y e; obtain ⟨view,parity⟩:=Prod.mk.inj e
    have tag i (bad : x i ≠ y i) : i.val + 1 = t := by
      have h:=congrFun view i; have g:=congrFun view (mate i)
      have before : i.val < t := by by_contra! no; exact bad (by simpa [mixed,no.not_gt] using h)
      have outside : t ≤ (mate i).val := by
        by_contra! inside; have eq : x (mate (mate i)) = y (mate (mate i)) := by
          change (if _ then T x (mate i) else _) = (if _ then T y (mate i) else _) at g
          rw [ite_eq_left inside,ite_eq_left inside] at g; exact g
        exact bad (by simpa only [twice] using eq)
      unfold mate at outside; split_ifs at outside <;> dsimp at outside <;> omega
    funext i; by_contra bad; have one:=tag i bad
    have others (j) (ne : j ≠ i) : x j = y j := by
      by_contra diff; have two:=tag j diff; exact ne (Fin.ext (by omega))
    have old:=sum_erase_add (s:=univ) x (mem_univ i)
    have new:=sum_erase_add (s:=univ) y (mem_univ i)
    have eq : (∑ j ∈ univ.erase i,x j) = ∑ j ∈ univ.erase i,y j := sum_congr rfl
      (fun j h => others j (mem_erase.mp h).1)
    rw [eq,parity,←new] at old; exact bad (add_left_cancel old)
  · intro S decode
    let even:=fun i : Fin k => (⟨2 * i.val,by omega⟩ : Fin (2 * k))
    have necessary i : even i ∈ S := by
      by_contra off
      let x:=fun j => if j = even i then (1 : ZMod 2) else 0
      let t:=2 * i.val + 1
      have equal : mixed T.toAddMonoidHom t x = mixed T.toAddMonoidHom t 0 := by
        funext j; by_cases written : j.val < t
        · have skip : mate j ≠ even i := by
            intro eq; have v:=congrArg Fin.val eq; dsimp only [even,mate] at v
            split_ifs at v <;> dsimp at v <;> dsimp only [t] at written <;> omega
          simp [mixed,written,T,exchange,x,skip]
        · have skip : j ≠ even i := by intro eq; subst j; dsimp [even,t] at written; omega
          simp [mixed,written,x,skip]
      have clash:=decode t (by dsimp [t]; have h:=i.isLt; omega) (a₁:=x) (a₂:=0) (Prod.ext equal (by
        funext j; have ne : j.val ≠ even i := fun eq => off (eq ▸ j.property); simp [x,ne]))
      have bad:=congrFun clash (even i); simp [x] at bad
    have inj : Function.Injective even := fun i j eq => Fin.ext (by
      have h:=congrArg Fin.val eq; dsimp [even] at h; omega)
    simpa using card_le_card_of_injOn (s:=univ) (t:=S) even (fun i _ => necessary i) inj.injOn

end TapeSyndromes
