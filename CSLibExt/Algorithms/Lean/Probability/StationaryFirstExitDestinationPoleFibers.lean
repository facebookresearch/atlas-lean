/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # First-exit destinations with an unrecorded initial state -/

@[expose] public section
namespace ExitDeck
open Finset

/-- **First-exit intensities record the destination but forget the origin.**
There are $n$ holding classes. A unit of stationary exit traffic in class
$q$ contributes its holding probability to the power $k$ after $k$ silent
ticks. The nonnegative integer entries of $D$ are destination-specific exit
traffic in a common unit. The reading is the resulting intensity at a named
destination, not a conditional probability given a change. The polynomial
formula is also defined for formal rational rates outside the unit interval.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
computations. The origin-erased stationary exit survey is local. Defined here. -/
def intensity {I : Type*} {n : ℕ} (rate : Fin n → ℚ) (D : Fin n → I → ℕ) (j : I) (k : ℕ) :=
  ∑ q, (D q j : ℚ) * rate q ^ k

/-- **The first delays separate the entire destination inventory on a common rate roster.**
On any common roster of $n$ pairwise distinct rational holding rates,
two nonnegative integer exit inventories give identical intensities for
all destinations and the first $n$ delays exactly when every class and
destination has the same number of tickets. Zero rows are allowed, so the
common roster may contain unused rates from either fit. The intensity unit
must be the same for the two inventories.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
transitions. Identification of the pooled destination inventory is local. Proved here. -/
theorem inventories {I : Type*} {n : ℕ} (rate : Fin n → ℚ) (distinct : Function.Injective rate)
    (D F : Fin n → I → ℕ) :
    (∀ j (k : Fin n), intensity rate D j k = intensity rate F j k) ↔ D = F := by
  constructor
  · intro h; funext q j
    let v := fun i : Fin n => (D i j : ℚ) - F i j
    have null : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct (fun k => by
      simpa only [intensity,v,sub_mul,sum_sub_distrib,sub_eq_zero] using
        (show intensity rate D j k - intensity rate F j k = 0 from sub_eq_zero.mpr (h j k)))
    have e := congrFun null q
    change (D q j : ℚ) - F q j = 0 at e
    exact_mod_cast sub_eq_zero.mp e
  · rintro rfl; exact fun _ _ => rfl

private theorem avoid {A B I : Type*} [Fintype A] [Fintype B] [DecidableEq I]
    (src : A → I) (dst : B → I) :
    (∃ f : A ≃ B, ∀ a, dst (f a) ≠ src a) ↔
    Fintype.card A = Fintype.card B ∧ ∀ i, (univ.filter (fun a => src a=i)).card ≤
      (univ.filter (fun b => dst b≠i)).card := by
  classical
  constructor
  · rintro ⟨f,h⟩; refine ⟨Fintype.card_congr f,fun i => ?_⟩
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro a ha; have e : src a=i := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,e ▸ h a⟩
  · rintro ⟨size,cap⟩
    let edge := fun a b => dst b ≠ src a
    obtain ⟨f,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp (by
      intro S
      by_cases emp : S=∅
      · simp [emp]
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
      by_cases one : ∀ a ∈ S, src a=src x
      · have sub : S ⊆ univ.filter (fun a => src a=src x) := by
          intro a ha; exact mem_filter.mpr ⟨mem_univ _,one a ha⟩
        refine (card_le_card sub).trans ((cap (src x)).trans (card_le_card ?_))
        intro b hb; exact mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp hb).2⟩
      · push Not at one; obtain ⟨y,hy,ne⟩:=one
        have all : (univ.filter (fun b => ∃ a ∈ S, edge a b))=univ := by
          ext b; simp only [mem_filter,mem_univ,true_and,iff_true]
          by_cases same : dst b=src x
          · exact ⟨y,hy,fun e => ne (e.symm.trans same)⟩
          · exact ⟨x,hx,same⟩
        rw [all,card_univ,←size]; exact card_le_univ S)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),ok⟩

/-- **Stationarity gives one departure slot for every arrival ticket at its destination.**
Each of the finite tickets $e$ has a named destination and an observed
holding class, while $c$ assigns a proposed holding class to each state.
For each class, match departure slots at states assigned that class to all
arrival tickets observed in it. A match must change state: the destination
may not equal the slot's state. A complete matching gives integer directed
traffic with balanced inflow and outflow at every state, including ties of
holding rates and states with no traffic.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite transitions.
This stationary integer-traffic realization is local. Defined here. -/
def realizes {E I Q : Type*} (dst : E → I) (tag : E → Q) (c : I → Q) :=
  ∀ q, ∃ f : {e // c (dst e)=q} ≃ {e // tag e=q}, ∀ a, dst (f a).val ≠ dst a.val

/-- **Class totals and single-site vetoes decide the feasible origin assignments.**
The finite arrival tickets give a destination and a holding class but no
source. Stationarity requires the same total departures as arrivals at each
state. For a proposed class assignment, equate the departure-slot and arrival
totals class by class. Within each class and at each site, there must also
be at least as many arrivals *away* from that site as there are departure
slots there. These conditions are sufficient for a simultaneous integer
realization with no self-exits; they do not assert uniqueness of its edges.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite-state random
updates. The exact assignment obstruction and traffic realization are local. Proved here. -/
theorem assignments {E I Q : Type*} [Fintype E] [DecidableEq I] [DecidableEq Q]
    (dst : E → I) (tag : E → Q) (c : I → Q) : realizes dst tag c ↔ ∀ q,
    Fintype.card {e // c (dst e)=q} = Fintype.card {e // tag e=q} ∧ ∀ j,
      (univ.filter (fun e : {e // c (dst e)=q} => dst e.val=j)).card ≤
      (univ.filter (fun e : {e // tag e=q} => dst e.val≠j)).card := by
  exact forall_congr' (fun q => avoid (fun e : {e // c (dst e)=q} => dst e.val)
    (fun e : {e // tag e=q} => dst e.val))

/-- **Matching the destination intensities and the loop-free assignment characterizes a full fit.**
A finite destination and class inventory is recorded in integer tickets, on
$n$ distinct rational rates with calibrated intensity units. A rival table
agrees through delays zero to $n-1$ and supports the proposed assignment
precisely when its entries are the ticket counts and every class satisfies
both the balance and the single-site inequalities. No origin labels or
individual transition edges are included in the observations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
computations. The joint first-exit fit criterion is local. Proved here. -/
theorem fits {E I : Type*} [Fintype E] [DecidableEq I] {n : ℕ} (rate : Fin n → ℚ)
    (distinct : Function.Injective rate) (dst : E → I) (tag : E → Fin n) (c : I → Fin n)
    (F : Fin n → I → ℕ) :
    let D := fun q j => (univ.filter (fun e => tag e=q ∧ dst e=j)).card
    ((∀ j (k : Fin n), intensity rate D j k = intensity rate F j k) ∧ realizes dst tag c) ↔
    D=F ∧ ∀ q, Fintype.card {e // c (dst e)=q} = Fintype.card {e // tag e=q} ∧ ∀ j,
      (univ.filter (fun e : {e // c (dst e)=q} => dst e.val=j)).card ≤
      (univ.filter (fun e : {e // tag e=q} => dst e.val≠j)).card := by
  intro D; exact and_congr (inventories rate distinct D F) (assignments dst tag c)


/-- **Every admissible assignment has a stationary process realizing all its exit intensities.**
The finite tickets have rational holding rates by class, each in
$[0,1)$. For any feasible site assignment, there is a permutation of tickets
whose jumps always change site and deliver the observed class. At a ticket,
stay with its assigned probability or move to the permutation successor.
The positive mass equal to the reciprocal of its exit probability is
stationary. Beginning with these unnormalized masses, the first change after
exactly $k$ silent ticks gives the recorded destination intensity at every
delay. On a nonempty pool division by total mass gives a stationary law.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
computations. The realizing stationary process and its all-delay readings are local. Proved
here. -/
theorem process {E I : Type*} [Fintype E] [DecidableEq I] {n : ℕ} (rate : Fin n → ℚ)
    (prob : ∀ q, 0 ≤ rate q ∧ rate q < 1) (dst : E → I) (tag : E → Fin n) (c : I → Fin n)
    (fit : realizes dst tag c) :
    let q := fun e => rate (c (dst e))
    let mass := fun e => 1/(1-q e)
    let D := fun t j => (univ.filter (fun e => tag e=t ∧ dst e=j)).card
    ∃ F : Equiv.Perm E, (∀ e, dst (F e)≠dst e ∧ tag (F e)=c (dst e)) ∧
      (∀ e, 0 < mass e ∧ 0 ≤ q e) ∧
      (∀ a : E → ℚ, (∑ e, mass e*(q e*a e+(1-q e)*a (F e)))=∑ e, mass e*a e) ∧
      ∀ j k, (∑ e, if dst (F e)=j then mass e*(1-q e)*q e^k else 0)=intensity rate D j k := by
  classical
  intro q mass D; choose f ok using fit
  let F:=((Equiv.sigmaFiberEquiv (fun e => c (dst e))).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv tag)
  have named e : dst (F e)≠dst e ∧ tag (F e)=c (dst e) :=
    ⟨ok _ ⟨e,rfl⟩,(f _ ⟨e,rfl⟩).property⟩
  have positive e : 0 < 1-q e := sub_pos.mpr (prob _).2
  have unit e : mass e*(1-q e)=1 := one_div_mul_cancel (positive e).ne'
  refine ⟨F,named,fun e => ⟨one_div_pos.mpr (positive e),(prob _).1⟩,?_,?_⟩
  · intro a
    have sep e : mass e*(q e*a e+(1-q e)*a (F e))=mass e*a e-a e+a (F e) := by
      linear_combination (a (F e)-a e) * unit e
    simp_rw [sep]; rw [sum_add_distrib,sum_sub_distrib,F.sum_comp a]; ring
  · intro j k
    let term := fun e => if dst e=j then rate (tag e)^k else 0
    have single e : (if dst (F e)=j then mass e*(1-q e)*q e^k else 0)=term (F e) := by
      simp [term,unit,(named e).2,q]
    simp_rw [single]; rw [F.sum_comp term]; unfold intensity
    have group t : (D t j : ℚ) * rate t^k =
        ∑ e, if tag e=t ∧ dst e=j then rate t^k else 0 := by
      simp [D,←sum_filter]
    simp_rw [group]; rw [sum_comm]; apply sum_congr rfl
    intro e _; by_cases a : dst e=j <;> simp [term,a]

end ExitDeck
