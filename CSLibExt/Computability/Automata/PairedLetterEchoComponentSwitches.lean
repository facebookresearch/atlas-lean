/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Recovering a pair of letter actions from same-letter echoes -/

@[expose] public section
namespace EchoSwitch

/-- **An echo camera reports both one-step endpoints and both homogeneous two-step endpoints.**
Starting at each named state, take a step with each of two letters and forget
which outcome used which letter. Separately read two steps with the *same*
letter both times, again forgetting its name. Equal outputs stay repeated in
each unordered pair. Neither letter action has to be invertible.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The echo camera is local. Defined here. -/
def camera {I : Type*} (t : I → Bool → I) (i : I) : Sym2 I × Sym2 I :=
  (s(t i false,t i true),s(t (t i false) false,t (t i true) true))

/-- **Switching one row exchanges only its assignment of the two letter names.**
A Boolean flag is supplied at each state. When it is true the false and true
successors trade places. A row where these two successors coincide never
changes its table, even if its flag changes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
two-letter rows. The local reassignment is local. Defined here. -/
def turn {I : Type*} (t : I → Bool → I) (s : I → Bool) (i : I) (b : Bool) := t i (s i ^^ b)

/-- **An echo links successor switches differently when the two child rows coincide.**
Write u and v for the false and true successors of the start. If their two
ordered transition rows are identical, the only demand is equality of their
switches when they are live (that is, their destinations differ). If their
rows differ, the start's own switch must agree with the switch of every live
child among u and v. The directed edges specified here record just these
equalities, including repeats or self edges; no transitions are excluded by
the edge orientation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named successor states. The echo links are local. Defined here. -/
def link {I : Type*} (t : I → Bool → I) (a b : I) :=
  ∃ i, let u:=t i false; let v:=t i true
       (t u=t v ∧ t u false≠t u true ∧ a=u ∧ b=v) ∨
       (t u≠t v ∧ a=i ∧ (b=u ∨ b=v) ∧ t b false≠t b true)

private theorem localLaw {I : Type*} (t : I → Bool → I) (s : I → Bool) (i : I) :
    let u:=t i false; let v:=t i true
    camera (turn t s) i=camera t i ↔
      ((t u=t v → t u false≠t u true → s u=s v) ∧ (t u≠t v →
        (t u false≠t u true → s i=s u) ∧ (t v false≠t v true → s i=s v))) := by
  classical
  have rows (u v : I) : t u=t v ↔ t u false=t v false ∧ t u true=t v true := by
    constructor
    · rintro eq; rw [eq]; simp
    · rintro ⟨a,b⟩; funext k; cases k <;> assumption
  dsimp only; simp only [rows, camera,turn,Prod.mk.injEq,Sym2.eq_iff]
  cases z : s i <;> cases u : s (t i false) <;> cases v : s (t i true) <;>
    simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false,u,v] <;> grind

private theorem echo {I : Type*} (t : I → Bool → I) (s : I → Bool) :
    camera (turn t s)=camera t ↔ ∀ a b,link t a b → s a=s b := by
  constructor
  · intro eq a b ⟨i,cond⟩
    obtain ⟨same,diff⟩:=(localLaw t s i).mp (congrFun eq i)
    rcases cond with ⟨e,l,rfl,rfl⟩|⟨e,rfl,(rfl|rfl),l⟩
    · exact same e l
    · exact (diff e).1 l
    · exact (diff e).2 l
  · intro edges; funext i; apply (localLaw t s i).mpr; constructor
    · intro e l; exact edges _ _ ⟨i,Or.inl ⟨e,l,rfl,rfl⟩⟩
    · intro e; constructor <;> intro l
      · exact edges _ _ ⟨i,Or.inr ⟨e,rfl,Or.inl rfl,l⟩⟩
      · exact edges _ _ ⟨i,Or.inr ⟨e,rfl,Or.inr rfl,l⟩⟩

private theorem first {I : Type*} (t g : I → Bool → I)
    (view : camera g = camera t) : ∃ s : I → Bool,
    (∀ i,t i false=t i true → s i=false) ∧ g=turn t s := by
  classical
  let s:=fun i => decide (g i false≠t i false)
  have row i:=Sym2.eq_iff.mp (congrArg Prod.fst (congrFun view i))
  refine ⟨s,?_,?_⟩
  · intro i blind; rcases row i with h|h <;> simp [s,h.1,blind]
  · funext i b; rcases row i with ⟨l,r⟩|⟨l,r⟩
    · cases b <;> simp [turn,s,l,r]
    · by_cases ne : t i true=t i false <;> cases b <;> simp [turn,s,l,r,ne]

/-- **Two echo reports permit precisely the linked row switches, uniquely off the blind rows.**
For any deterministic two-letter table and any rival on the same named
states, their camera reports agree at every state exactly when the rival is
obtained from a unique switch field that is false on all blind rows and
constant across every echo link. Thus equal child rows can constrain one
another *without* tying their switches to the start. Distinct live children
with different ordered rows must instead follow the parent. No transitivity,
reversibility, finite-state or reachability assumption is used.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic letter actions. The echo fiber is local. Proved here. -/
theorem classify {I : Type*} (t g : I → Bool → I) : camera g=camera t ↔
    ∃! s : I → Bool, (∀ i,t i false=t i true → s i=false) ∧
      (∀ a b,link t a b → s a=s b) ∧ g=turn t s := by
  constructor
  · intro eq; obtain ⟨s,blind,repr⟩:=first t g eq
    have e:=(echo t s).mp (repr ▸ eq)
    refine ⟨s,⟨blind,e,repr⟩,?_⟩
    intro v ⟨zero,_,val⟩; funext i; by_cases dead : t i false=t i true
    · rw [zero i dead,blind i dead]
    · have h:=congrFun (congrFun (val.symm.trans repr) i) false
      cases u : v i <;> cases w : s i <;> simp_all [turn]
  · rintro ⟨s,⟨_,lin,rfl⟩,_⟩; exact (echo t s).mpr lin

private theorem both {I : Type*} (t : I → Bool → I) {a b : I} (edge : link t a b) :
    t a false≠t a true ∧ t b false≠t b true := by
  obtain ⟨i,cond⟩:=edge
  rcases cond with ⟨eq,ne,rfl,rfl⟩|⟨ne,rfl,_,live⟩
  · exact ⟨ne,eq ▸ ne⟩
  · exact ⟨fun e => ne (congrArg t e),live⟩

private theorem along {I : Type*} (t : I → Bool → I) (s : I → Bool)
    (rule : ∀ a b, link t a b → s a = s b) :
    ∀ a b : {i // t i false≠t i true}, Relation.EqvGen (fun x y => link t x.val y.val) a b →
      s a.val=s b.val := by
  intro a b h; induction h with
  | rel x y e => exact rule _ _ e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

/-- **Every unprobed live echo component contributes exactly two distinct ordered tables.**
There are finitely many named states. Give a finite naming of the connected
components of live rows: every component name occurs, and two live states
get the same name exactly when they are linked by a possibly reversed chain
of echo edges. In addition to the two unordered reports at every state, read
the false-letter destination at each site of a specified finite set. The
number of tables giving all the same readings as the reference is two to the
number of components containing no such site. A named probe on a blind row
removes no choice; one in a live component fixes that whole component.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
named state transitions. The conditioned echo census is local. Proved here. -/
theorem census {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (t : I → Bool → I) (c : {i // t i false ≠ t i true} → C) (onto : Function.Surjective c)
    (classes : ∀ a b, c a = c b ↔ Relation.EqvGen (fun x y => link t x.val y.val) a b)
    (P : Finset I) :
    open Classical in
    let F := Finset.univ.filter (fun k => ∀ i,c i=k → i.val ∉ P)
    (Finset.univ.filter (fun g : I → Bool → I => camera g=camera t ∧
      ∀ i ∈ P,g i false=t i false)).card=2^F.card := by
  classical
  intro F
  let extBit (v : F → Bool) (i : I) := if h : t i false≠t i true then
    if m : c ⟨i,h⟩ ∈ F then v ⟨c ⟨i,h⟩,m⟩ else false else false
  let table:=fun v => turn t (extBit v)
  have atLive (v : F → Bool) (i : {i // t i false≠t i true}) : extBit v i.val=
      if m : c i ∈ F then v ⟨c i,m⟩ else false := by simp [extBit,i.prop]
  have pinned (v : F → Bool) (i : I) (h : i ∈ P) : extBit v i=false := by
    by_cases ne : t i false=t i true; · simp [extBit,ne]
    let x : {i // t i false≠t i true}:=⟨i,ne⟩
    have absent : c x ∉ F := fun m => ((Finset.mem_filter.mp m).2 x rfl) h
    exact (atLive v x).trans (by simp [absent])
  have eq : Finset.univ.filter (fun g : I → Bool → I => camera g=camera t ∧
      ∀ i ∈ P,g i false=t i false)=Finset.univ.image table := by
    ext g; constructor
    · intro gm; obtain ⟨same,read⟩:=(Finset.mem_filter.mp gm).2
      obtain ⟨s,⟨blind,rule,repr⟩,_⟩:=(classify t g).mp same
      let r:=Function.surjInv onto; have sec : ∀ k,c (r k)=k := Function.rightInverse_surjInv onto
      let v:=fun k : F => s (r k.val).val
      refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,?_⟩
      suffices extBit v=s by simp [table,this,repr]
      funext i; by_cases ne : t i false=t i true; · simp [extBit,ne,blind i ne]
      let x : {i // t i false≠t i true}:=⟨i,ne⟩
      change extBit v x.val=s x.val; rw [atLive]; split_ifs with m
      · exact along t s rule _ _ ((classes _ _).mp (sec _))
      · have witness : ∃ y, c y=c x ∧ y.val ∈ P := by
          by_contra! no; apply m; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
        obtain ⟨y,cy,yp⟩:=witness; have match':=read _ yp; rw [repr] at match'
        have off : s y.val=false := by
          cases by' : s y.val with
          | false => rfl
          | true =>
            change t y.val (s y.val ^^ false)=t y.val false at match'
            rw [Bool.xor_false,by'] at match'; exact False.elim (y.prop match'.symm)
        exact off.symm.trans (along t s rule _ _ ((classes _ _).mp cy))
    · intro gm; obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp gm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(echo t (extBit v)).mpr ?_,?_⟩
      · intro a b edge; obtain ⟨la,lb⟩:=both t edge
        let x : {i // t i false≠t i true}:=⟨a,la⟩; let y : {i // t i false≠t i true}:=⟨b,lb⟩
        have h:= (classes x y).mpr (Relation.EqvGen.rel _ _ edge)
        rw [atLive v x,atLive v y]; simp only [h]
      · intro i m; simp [table,turn,pinned _ i m]
  rw [eq,Finset.card_image_of_injective _ (by
    intro a b h; funext k; obtain ⟨x,hx⟩:=onto k.val
    have z:=congrFun (congrFun h x.val) false; change turn t (extBit a) x.val false=_ at z
    have cm : c x ∈ F := hx ▸ k.prop
    dsimp only [table,turn] at z; rw [atLive a x,atLive b x] at z
    simp only [cm,↓reduceDIte,Bool.xor_false] at z
    have inj : Function.Injective (t x.val) := by
      intro u v same; cases u <;> cases v <;>
        first | rfl | exact False.elim (x.prop same) | exact False.elim (x.prop same.symm)
    have bits : a ⟨c x,cm⟩=b ⟨c x,cm⟩ := inj z
    have same : (⟨c x,cm⟩:F)=k := Subtype.ext hx
    simpa only [same] using bits)]
  simp

/-- **One cheapest live row in each echo component is a minimum-price separating supplement.**
The finite roster, two-letter table and surjective naming of the echo
components of its live rows are given. Each extra probe names the false-letter
destination at one site and has a nonnegative natural price. Give a cheapest
live representative in each component; such choices exist since every named
component is nonempty. These representatives suffice to distinguish the
reference among all ordered tables with identical echo reports. No successful
supplement, even one including blind probes, has lower total price.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named state probes. The echo supplement price is local. Proved here. -/
theorem price {I C : Type*} [Finite I] [Fintype C] [DecidableEq I]
    (t : I → Bool → I) (c : {i // t i false ≠ t i true} → C) (onto : Function.Surjective c)
    (classes : ∀ a b, c a = c b ↔ Relation.EqvGen (fun x y => link t x.val y.val) a b)
    (w : I → ℕ) (r : C → {i // t i false ≠ t i true}) (sec : ∀ k, c (r k) = k)
    (cheap : ∀ i, w (r (c i)).val ≤ w i.val) :
    let safe:=fun (P : Finset I) => ∀ g,camera g=camera t → (∀ i ∈ P,g i false=t i false) → g=t
    let chosen:=Finset.univ.image (fun k => (r k).val)
    safe chosen ∧ (∑ i ∈ chosen,w i)=∑ k,w (r k).val ∧
      ∀ P : Finset I,safe P → (∑ k,w (r k).val)≤∑ i ∈ P,w i := by
  classical
  let _ := Fintype.ofFinite I
  intro safe chosen
  have cover (P : Finset I) : safe P ↔ ∀ k,∃ i,c i=k ∧ i.val ∈ P := by
    let F:=Finset.univ.filter (fun k => ∀ i,c i=k → i.val ∉ P)
    let G:=Finset.univ.filter (fun g : I → Bool → I => camera g=camera t ∧
      ∀ i ∈ P,g i false=t i false)
    have num : G.card=2^F.card := census t c onto classes P
    have ref : t ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,fun _ _ => rfl⟩
    have unique : safe P ↔ G={t} := by
      constructor
      · intro h; ext g; rw [Finset.mem_singleton]; constructor
        · intro gm; exact h g (Finset.mem_filter.mp gm).2.1 (Finset.mem_filter.mp gm).2.2
        · rintro rfl; exact ref
      · intro eq g h m; have gm : g ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,m⟩
        rw [eq,Finset.mem_singleton] at gm; exact gm
    rw [unique]; constructor
    · intro eq k; rw [eq,Finset.card_singleton] at num; by_contra! no
      have km : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
      have p:=Finset.card_pos.mpr ⟨k,km⟩; exact (Nat.one_lt_pow (by omega) (by decide : 1<2)).ne num
    · intro h; have empty : F=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro k km; obtain ⟨i,ci,im⟩:=h k
        exact (Finset.mem_filter.mp km).2 i ci im
      rw [empty,Finset.card_empty,pow_zero] at num; obtain ⟨g,eq⟩:=Finset.card_eq_one.mp num
      rw [eq,Finset.mem_singleton] at ref; rwa [ref.symm] at eq
  have distinct (f : C → {i // t i false≠t i true}) (key : ∀ k,c (f k)=k) :
      Function.Injective (fun k => (f k).val) := by
    intro a b h; have e : f a=f b := Subtype.ext h; rw [←key a,←key b,e]
  refine ⟨(cover chosen).mpr (fun k =>
    ⟨r k,sec k,Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩),?_,?_⟩
  · exact Finset.sum_image (distinct r sec).injOn
  · intro P good; choose f key keep using (cover P).mp good
    have less k : w (r k).val≤w (f k).val := by simpa [key k] using cheap (f k)
    have incl : Finset.univ.image (fun k => (f k).val)⊆P := by
      intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx; exact keep i
    calc (∑ k,w (r k).val) ≤ ∑ k,w (f k).val := Finset.sum_le_sum (fun i _ => less i)
         _ = ∑ i ∈ Finset.univ.image (fun k => (f k).val),w i :=
           (Finset.sum_image (distinct f key).injOn).symm
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)

end EchoSwitch
