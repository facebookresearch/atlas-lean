/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Recovering two boundary laws from single-pass and two-pass return readings -/

@[expose] public section
namespace SwapReturn
open Finset

/-- **One pass exchanges the letters on the two sides of its chosen boundary.**
The positions are numbered from zero. The word can be extended arbitrarily
beyond the finite test segment. At a chosen boundary i exchange the letters
at positions i and i plus one; all other positions retain their old values.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The local exchange experiment is specified here. Defined here. -/
def swap (w : ℕ → Bool) (i j : ℕ) : Bool :=
  if j=i then w (i+1) else if j=i+1 then w i else w j

private theorem unchanged (w : ℕ → Bool) (i : ℕ) : swap w i=w ↔ w i=w (i+1) := by
  constructor
  · intro h; simpa [swap] using (congrFun h i).symm
  · intro h; funext j; by_cases a : j=i <;> by_cases b : j=i+1 <;> simp_all [swap]

private theorem twice (w : ℕ → Bool) (i : ℕ) : swap (swap w i) i=w := by
  funext j; by_cases a : j=i <;> by_cases b : j=i+1 <;> simp_all [swap]

private theorem same (w : ℕ → Bool) (i j : ℕ) : swap w i=swap w j ↔
    i=j ∨ (w i=w (i+1) ∧ w j=w (j+1)) := by
  have left (i j : ℕ) (lt : i<j) (eq : swap w i=swap w j) : w i=w (i+1) := by
    have h:=congrFun eq i; simpa [swap,lt.ne,show i≠j+1 by omega] using h.symm
  constructor
  · intro eq; rcases lt_trichotomy i j with l|e|g
    · have h:=left i j l eq
      exact Or.inr ⟨h,(unchanged w j).mp (eq.symm.trans ((unchanged w i).mpr h))⟩
    · exact Or.inl e
    · have h:=left j i g eq.symm
      exact Or.inr ⟨(unchanged w i).mp (eq.trans ((unchanged w j).mpr h)),h⟩
  · rintro (rfl|⟨a,b⟩); · rfl
    exact ((unchanged w i).mpr a).trans ((unchanged w j).mpr b).symm

/-- **Every boundary mask has a binary test word, and a two-pass return has only two causes.**
Given a finite set of active boundaries, start with false and toggle the next
letter exactly at each active boundary. After two chosen adjacent exchanges,
the word returns exactly when both passes chose inactive boundaries or when
they chose the same active one. This holds also for two neighboring distinct
choices and for masks containing consecutive changes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary words. The exact return test is local. Proved here. -/
theorem masks (S : Finset ℕ) : ∃ w : ℕ → Bool, (∀ i, w i ≠ w (i+1) ↔ i ∈ S) ∧
    ∀ i j, swap (swap w i) j = w ↔ (i ∉ S ∧ j ∉ S) ∨ (i=j ∧ i ∈ S) := by
  let w : ℕ → Bool := Nat.rec false (fun i b => if i ∈ S then !b else b)
  have active i : w i≠w (i+1) ↔ i ∈ S := by
    change w i≠(if i ∈ S then !(w i) else w i) ↔ _
    by_cases h : i ∈ S <;> cases w i <;> simp [h]
  refine ⟨w,active,?_⟩; intro i j
  have undo : swap (swap w i) j=w ↔ swap w i=swap w j := by
    constructor
    · intro h; exact (twice (swap w i) j).symm.trans (congrArg (fun v => swap v j) h)
    · intro h; rw [h,twice]
  rw [undo,same]; have a:=active i; have b:=active j; grind

/-- **The two-pass return rate is the product of missed-mask masses plus the shared active hits.**
The finite mask lists the boundaries between unequal letters. On each of two
independent passes choose one boundary according to its own probability law.
Both choices outside the mask always return the word. Inside, both choices
must name the same boundary. The first instrument chooses one pass uniformly
and measures its unchanged probability; it is convenient to record the sum
of the two change probabilities instead. The formulas extend to rational
weights without a normalization condition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed positions. These two readings are local. Defined here. -/
def meter {I : Type*} (p q : I → ℚ) (S : Finset I) : ℚ × ℚ :=
  let a:=∑ i ∈ S,p i
  let b:=∑ i ∈ S,q i
  (a+b,(1-a)*(1-b)+∑ i ∈ S,p i*q i)

private theorem singles (a b c d : ℚ) : (a+b=c+d ∧ (1-a)*(1-b)+a*b=(1-c)*(1-d)+c*d) ↔
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · rintro ⟨sum,prod⟩; have z : (a-c)*(a-d)=0 := by linear_combination (a-1/2)*sum-prod/2
    rcases mul_eq_zero.mp z with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring

private def pick {I : Type*} (x y : I → ℚ) (s : I → Bool) i := if s i then y i else x i

private theorem pair {I : Type*} [DecidableEq I] (x y : I → ℚ) (s : I → Bool) {i j : I}
    (ne : i ≠ j) : meter (pick x y s) (pick y x s) {i,j}=meter x y {i,j} ↔
      x i=y i ∨ x j=y j ∨ s i=s j := by
  have cross (a b c d : ℚ) :
      ((1-(a+d))*(1-(b+c))+(a*b+d*c)=(1-(a+c))*(1-(b+d))+(a*b+c*d)) ↔ a=b ∨ c=d := by
    constructor
    · intro h; have z : (a-b)*(c-d)=0 := by linear_combination h
      simpa only [mul_eq_zero,sub_eq_zero] using z
    · rintro (rfl|rfl) <;> ring
  cases h : s i <;> cases g : s j
  · simp [meter,pick,sum_pair ne,h,g]
  · simp only [meter,pick,sum_pair ne,h,g,Bool.false_eq_true,ite_false,ite_true,
      or_false,Prod.mk.injEq]
    constructor
    · intro eq; apply (cross (x i) (y i) (x j) (y j)).mp; linear_combination eq.2
    · intro e; refine ⟨by ring,?_⟩; linear_combination (cross (x i) (y i) (x j) (y j)).mpr e
  · simp only [meter,pick,sum_pair ne,h,g,Bool.false_eq_true,ite_false,ite_true,
      Bool.true_eq_false,or_false,Prod.mk.injEq]
    constructor
    · intro eq; apply (cross (x i) (y i) (x j) (y j)).mp; linear_combination eq.2
    · intro e; refine ⟨by ring,?_⟩; linear_combination (cross (x i) (y i) (x j) (y j)).mpr e
  · simp only [meter,pick,sum_pair ne,h,g,ite_true,or_true,iff_true,Prod.mk.injEq]
    constructor <;> ring

/-- **Singleton and selected pair masks leave exactly the balanced switches of linked sites.**
Give two independent normalized rational boundary laws on a finite roster,
and two proposed rival normalized laws. Read both meters on every singleton
and on the pairs of a specified relation, which may be directed or include
loops. Every rival is obtained by exchanging the pass assignments at sites.
Use false at equal-rate sites for uniqueness. Among unequal-rate sites the
switch must agree across each measured pair, hence along every connected
chain. The total first-pass difference on the switched sites must vanish;
this is needed even for disconnected measurements. Conversely those switches
preserve every reading. Nonnegativity is automatic when switching actual
probability laws; the algebra also holds for signed normalized tables.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named positions. The global balance test is local. Proved here. -/
theorem fiber {I : Type*} [Fintype I] [DecidableEq I] (p q a b : I → ℚ)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (E : I → I → Prop) :
    ((∑ i,a i)=1 ∧ (∑ i,b i)=1 ∧ (∀ i,meter a b {i}=meter p q {i}) ∧
      (∀ i j,E i j → meter a b {i,j}=meter p q {i,j})) ↔
      ∃! s : I → Bool,(∀ i,p i=q i → s i=false) ∧
        (∀ i j,E i j → p i≠q i → p j≠q j → s i=s j) ∧
        (∑ i,if s i then q i-p i else 0)=0 ∧
        (∀ i,a i=(if s i then q i else p i) ∧ b i=(if s i then p i else q i)) := by
  classical
  have one (i : I) : meter a b {i}=meter p q {i} ↔
      (a i=p i ∧ b i=q i) ∨ (a i=q i ∧ b i=p i) := by
    simpa [meter] using singles (a i) (b i) (p i) (q i)
  have changeSum (x y : I → ℚ) (s : I → Bool) :
      (∑ i,pick x y s i)=(∑ i,x i)+∑ i,if s i then y i-x i else 0 := by
    rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; cases eq : s i <;> simp [pick,eq]
  constructor
  · rintro ⟨an,_,rows,pairs⟩; let s:=fun i => decide (a i≠p i)
    have atSite i : a i=pick p q s i ∧ b i=pick q p s i := by
      rcases (one i).mp (rows i) with h|h <;> by_cases eq : a i=p i <;> simp_all [s,pick]
    have ae : a=pick p q s := funext (fun i => (atSite i).1)
    have be : b=pick q p s := funext (fun i => (atSite i).2)
    have total:=changeSum p q s; rw [←ae,an,pn] at total
    refine ⟨s,⟨?_,?_,by linarith,atSite⟩,?_⟩
    · intro i eq; rcases (one i).mp (rows i) with h|h <;> simp [s,h,eq]
    · intro i j e li lj; by_cases ij : i=j; · rw [ij]
      have h:=pairs i j e; rw [ae,be] at h
      exact ((pair p q s ij).mp h).resolve_left li |>.resolve_left lj
    · intro t h; funext i; by_cases eq : p i=q i
      · have h':=h.1 i eq; rw [h']; dsimp [s]; have ax:=(atSite i).1
        simp [pick,eq] at ax; simp [ax,eq]
      · have ax:=(h.2.2.2 i).1; cases b' : t i <;> simp [b'] at ax <;> simp [s,ax,Ne.symm eq]
  · rintro ⟨s,⟨_,link,bal,row⟩,_⟩; have ae : a=pick p q s := funext (fun i => (row i).1)
    have be : b=pick q p s := funext (fun i => (row i).2)
    have rev : (∑ i,if s i then p i-q i else 0) = -∑ i,if s i then q i-p i else 0 := by
      rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _; cases s i <;> simp
    refine ⟨by rw [ae,changeSum,pn,bal,add_zero],
      by rw [be,changeSum,qn,rev,bal,neg_zero,add_zero],?_,?_⟩
    · intro i; apply (one i).mpr; have h:=row i
      cases e : s i
      · left; simpa only [e,Bool.false_eq_true,ite_false] using h
      · right; simpa only [e,ite_true] using h
    · intro i j e; by_cases ij : i=j
      · subst j; rw [insert_eq_of_mem (mem_singleton_self i)]; apply (one i).mpr; have h:=row i
        cases eq : s i
        · left; simpa only [eq,Bool.false_eq_true,ite_false] using h
        · right; simpa only [eq,ite_true] using h
      · rw [ae,be]; apply (pair p q s ij).mpr
        by_cases h : p i=q i; · exact Or.inl h
        by_cases h' : p j=q j; · exact Or.inr (Or.inl h')
        exact Or.inr (Or.inr (link i j e h h'))

/-- **Each zero-sum subfamily of linked components gives one ordered pair of rival laws.**
Take two normalized rational laws, all singleton masks and the specified
pair masks. Name the components of unequal-rate sites: every name is attained
by a live site, and two live sites have the same name exactly when connected
by measured pairs through live sites, ignoring edge direction. Names assigned
to equal-rate sites do not matter. In each component add the second pass
mass minus the first. A subfamily can exchange the two passes precisely when
its total difference is zero. Different subfamilies give different ordered
pairs. Complementing a subfamily exchanges the two whole passes, so when at
least one site is live the empty and full subfamilies are the same unordered
answer. In particular no proper nonempty zero-sum subfamily means the laws
are determined up to pass order even if the graph is disconnected.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed-word tests. The component balance census is local. Proved here. -/
theorem components {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (p q : I → ℚ) (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (E : I → I → Prop) (c : I → C)
    (rep : ∀ k, ∃ i, c i = k ∧ p i ≠ q i)
    (parts : ∀ i j, p i ≠ q i → p j ≠ q j → (c i = c j ↔
      Relation.EqvGen (fun x y => E x y ∧ p x ≠ q x ∧ p y ≠ q y) i j)) :
    open scoped Classical in
    let flip:=fun (S : Finset C) i => decide (p i≠q i ∧ c i ∈ S)
    let family:=fun S => ((fun i => if flip S i then q i else p i),
      fun i => if flip S i then p i else q i)
    let cost:=fun k => ∑ i ∈ univ.filter (fun i => c i=k),(q i-p i)
    let feasible:=(univ : Finset (Finset C)).filter (fun S => (∑ k ∈ S,cost k)=0)
    (feasible.image family).card=feasible.card ∧ ∀ a b : I → ℚ,
      (a,b) ∈ feasible.image family ↔ (∑ i,a i)=1 ∧ (∑ i,b i)=1 ∧
        (∀ i,meter a b {i}=meter p q {i}) ∧ ∀ i j,E i j → meter a b {i,j}=meter p q {i,j} := by
  classical
  intro flip family cost feasible
  have inj : Function.Injective family := by
    intro X Y eq; ext k; obtain ⟨i,ci,live⟩:=rep k
    have h:=congrFun (congrArg Prod.fst eq) i
    change (if flip X i then q i else p i)=(if flip Y i then q i else p i) at h
    by_cases x : k ∈ X <;> by_cases y : k ∈ Y <;> simp_all [flip]
  have balance (S : Finset C) : (∑ i,if flip S i then q i-p i else 0)=∑ k ∈ S,cost k := by
    dsimp only [cost]; simp_rw [sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro i _
    by_cases l : p i=q i <;> by_cases m : c i ∈ S <;> simp [flip,l,m]
  refine ⟨card_image_of_injective _ inj,?_⟩
  intro a b; rw [fiber p q a b pn qn E]; constructor
  · rintro pairmem; obtain ⟨S,sm,eq⟩:=mem_image.mp pairmem
    have row i : a i=pick p q (flip S) i ∧ b i=pick q p (flip S) i :=
      ⟨(congrFun (congrArg Prod.fst eq) i).symm,(congrFun (congrArg Prod.snd eq) i).symm⟩
    refine ⟨flip S,⟨fun i e => by simp [flip,e],?_,(balance S).trans (mem_filter.mp sm).2,row⟩,?_⟩
    · intro i j e li lj; have key:=(parts i j li lj).mpr (.rel _ _ ⟨e,li,lj⟩); simp [flip,key,li,lj]
    · intro s h; funext i; by_cases l : p i=q i
      · simp [h.1 i l,flip,l]
      · have v:=((h.2.2.2 i).1).symm.trans (row i).1
        change (if s i then q i else p i)=(if flip S i then q i else p i) at v
        revert v; cases s i <;> cases flip S i <;> simp [l,Ne.symm l]
  · rintro ⟨s,⟨blind,link,bal,row⟩,_⟩
    let S:=univ.filter (fun k => ∃ i,c i=k ∧ s i=true ∧ p i≠q i)
    have join i j (walk : Relation.EqvGen (fun x y => E x y ∧ p x≠q x ∧ p y≠q y) i j) :
        s i=s j := by
      induction walk with
      | rel _ _ h => exact link _ _ h.1 h.2.1 h.2.2
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
    have equal : flip S=s := by
      funext i; by_cases l : p i=q i
      · simp [flip,l,blind i l]
      · by_cases e : s i=true
        · have m : c i ∈ S := mem_filter.mpr ⟨mem_univ _,i,rfl,e,l⟩; simp [flip,m,l,e]
        · have no : c i ∉ S := by
            intro m; obtain ⟨j,jc,t,lj⟩:=(mem_filter.mp m).2
            exact e ((join i j ((parts i j l lj).mp jc.symm)).trans t)
          simp [flip,no,Bool.eq_false_iff.mpr e]
    apply mem_image.mpr; refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [←balance,equal,bal]
    · apply Prod.ext <;> funext i
      · exact (equal ▸ (row i).1).symm
      · exact (equal ▸ (row i).2).symm

end SwapReturn
