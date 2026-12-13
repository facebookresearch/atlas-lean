/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Sparse comparisons for reversible omission experiments -/

@[expose] public section
namespace OmitOrder
open Finset Relation

/-- **Erasing named slots skips precisely their physical instructions.**
Multiplication is in the written order, with a mandatory calibration on the right. The slot
value is a reversible action. The result is the whole action, not its value at one named
starting state. A positive test on a name means its physical instruction is omitted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter actions. The named omission experiment is local. Defined here. -/
def output {I G : Type*} [Group G] (word : List (I × G)) (tail : G) (skipSlot : I → Bool) :=
  ((word.filter (fun e => !(skipSlot e.1))).map Prod.snd).prod * tail

private def record {I G : Type*} [Group G] (D : I → G) (skipSlot : I → Bool) (w : List I) :=
  ((w.filter skipSlot).map D).prod

private def encode {I G : Type*} [Group G] (D : I → G) (E : G) : List I → G → List (I × G) × G
  | [],p => ([],p⁻¹ * E)
  | i::s,p =>
    let g := p⁻¹ * (D i)⁻¹ * p
    let rest := encode D E s (p * g)
    ((i,g)::rest.1,rest.2)

private theorem physical {I G : Type*} [Group G] (D : I → G) (E : G) (w : List I) (p : G)
    (skipSlot : I → Bool) : let run := encode D E w p
      p * output run.1 run.2 skipSlot = record D skipSlot w * E := by
  induction w generalizing p with
  | nil => simp [encode,output,record]
  | cons i s ih =>
    let g := p⁻¹ * (D i)⁻¹ * p; have next:=ih (p * g)
    change p *
      ((List.map Prod.snd (List.filter _ ((i,g)::(encode D E s (p * g)).1))).prod *
        (encode D E s (p * g)).2) = _
    cases truth : skipSlot i
    · simp only [List.filter_cons,truth,Bool.not_false,↓reduceIte,List.map_cons,
        List.prod_cons,record,Bool.false_eq_true,mul_assoc] at *
      simpa [output,mul_assoc] using next
    · change (p * g) * output (encode D E s (p * g)).1 (encode D E s (p * g)).2 skipSlot =
        record D skipSlot s * E at next
      have q : D i * (p * g) = p := by dsimp [g]; group
      have use:=congrArg (D i * ·) next; rw [←mul_assoc,q] at use
      simpa [output,record,truth,mul_assoc] using use

private theorem slots {I G : Type*} [Group G] (D : I → G) (E : G) (w : List I) (p : G) :
    (encode D E w p).1.map Prod.fst = w := by induction w generalizing p <;> simp_all [encode]

/-- **Every proposed order of transported omission effects has a physical realization.**
Give each slot of a finite word an instruction name. Prescribe one group element per name
and an arbitrary full output action. On distinct names these elements are the normalized
single-omission effects. In any chosen
order there is a list of reversible slot actions followed by an unerasable calibration. For
every erased subfamily its output is the ordered product of exactly the erased effects, times
the full output. Thus singleton observations put no constraint on the hidden order, even
when the whole maps are known rather than just one state's response.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word transitions. The realizability of omission effects is local. Proved here. -/
theorem realize {I G : Type*} [Group G] (D : I → G) (E : G) (w : List I) :
    ∃ p : List (I × G), ∃ t, p.map Prod.fst = w ∧ ∀ skipSlot,
      output p t skipSlot = ((w.filter skipSlot).map D).prod * E := by
  exact ⟨_,_,slots D E w 1,fun skipSlot => by
    simpa only [one_mul,record] using physical D E w 1 skipSlot⟩

/-- **A double omission sees the order of the two transported effects through their product.**
The two named slots have distinct ranks in a proposed ordering. Their normalized read is
formed before appending the common full action. It uses the earlier effect first. Identical
names need no comparison; this definition gives their repeated product if requested.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered deterministic actions. The normalized two-slot read is local. Defined here. -/
def pairRead {I G : Type*} [Mul G] (D : I → G) (rank : I → ℕ) (i j : I) :=
  if rank i < rank j then D i * D j else D j * D i

private theorem ordered {I G : Type*} [Semigroup G] (D : I → G) (s r : I → ℕ) {i j : I}
    (lo : s i < s j) (non : ¬Commute (D i) (D j)) :
    pairRead D s i j = pairRead D r i j ↔ r i < r j := by
  unfold pairRead; rw [ite_eq_left lo]; by_cases e : r i < r j
  · simp [e]
  · simp [e,show D i * D j ≠ D j * D i from non]

private theorem compat {I G : Type*} [DecidableEq I] [Group G] (D : I → G) (w v : List I)
    (dn : w.Nodup) (en : v.Nodup)
    (perm : w.Perm v) (agree : w.Pairwise (fun x y => v.idxOf x < v.idxOf y ∨ Commute (D x) (D y)))
    : (w.map D).prod = (v.map D).prod := by
  classical
  induction v generalizing w with
  | nil => obtain rfl:=List.Perm.eq_nil perm; rfl
  | cons a v ih =>
    have aw:=perm.symm.mem_iff.mp (List.mem_cons_self : a ∈ a::v)
    obtain ⟨p,q,rfl⟩:=List.append_of_mem aw
    have nd:=List.nodup_append.mp dn
    have ap : a ∉ p := fun m => nd.2.2 a m a (by simp) rfl
    have aq : a ∉ q := (List.nodup_cons.mp nd.2.1).1
    have h:=List.pairwise_append.mp agree
    have shift : Commute (D a) (p.map D).prod := Commute.list_prod_right _ _ (by
      intro y hy; obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      have hit:=h.2.2 x hx a (by simp)
      simp only [List.idxOf_cons_self,not_lt_zero,false_or] at hit; exact hit.symm)
    have d' : (p++q).Nodup := List.nodup_append.mpr ⟨nd.1,(List.nodup_cons.mp nd.2.1).2,
      fun x hx y hy => nd.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have p' : (p++q).Perm v := by
      apply (List.perm_ext_iff_of_nodup d' en.of_cons).mpr; intro x
      have eq:=perm.mem_iff (a:=x); by_cases e : x = a <;> simp_all
    have pw : (p++q).Pairwise (fun x y => (a::v).idxOf x < (a::v).idxOf y ∨ Commute (D x) (D y)) :=
      List.pairwise_append.mpr ⟨h.1,(List.pairwise_cons.mp h.2.1).2,
        fun x hx y hy => h.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have ref:=ih _ d' en.of_cons p' (pw.imp_of_mem (by
      intro x y hx hy t; have fresh : a ∉ p++q := by simp [ap,aq]
      have xa : x ≠ a := fun e => fresh (e ▸ hx); have ya : y ≠ a := fun e => fresh (e ▸ hy)
      simpa [List.idxOf_cons_ne _ xa.symm,List.idxOf_cons_ne _ ya.symm] using t))
    simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons] at ref ⊢
    rw [←mul_assoc,←shift.eq,mul_assoc,ref]

/-- **A reference pair is forced by a sparse double-omission menu exactly through directed paths.**
The finite roster has distinct natural ranks in the reference order. All single-omission
effects and the full output are fixed. The measured directed pairs are forward in that order
and have noncommuting transported effects; commuting pairs give no order information. For an
unmeasured or measured forward pair with noncommuting effects, every rival ordering agreeing
on the measured pairs gives the same double omission on that pair exactly when it is reachable
along the measured arrows. If there is no such path, an actual strict rival order reverses the
pair while retaining every measured reading. The criterion does not require a transitive menu.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered transitions. The sparse double-omission certificate is local. Proved here. -/
theorem forces {I G : Type*} [Finite I] [Group G] (D : I → G) (s : I → ℕ)
    (inj : Function.Injective s)
    (M : I → I → Prop) (fwd : ∀ i j, M i j → s i < s j ∧ ¬Commute (D i) (D j))
    (x y : I) (xy : s x < s y) (non : ¬Commute (D x) (D y)) :
    (∀ r : I → ℕ, Function.Injective r → (∀ i j, M i j → pairRead D s i j = pairRead D r i j) →
      pairRead D s x y = pairRead D r x y) ↔ ReflTransGen M x y := by
  classical
  constructor
  · intro all; by_contra no; let _ : Nonempty I:=⟨x⟩
    obtain ⟨q,top⟩:=Finite.exists_max s; let n:=s q + 1
    let P:=fun i => ReflTransGen M i y
    let r:=fun i => if P i then s i else n + s i
    have rx : r y < r x := by have low:=top y; simp [r,P,no,ReflTransGen.refl,n]; omega
    have one : Function.Injective r := by
      intro i j eq; have u:=top i; have v:=top j; dsimp only [r,n] at eq
      split_ifs at eq <;> apply inj <;> omega
    have same i j (edge : M i j) :
    pairRead D s i j = pairRead D r i j := by
      obtain ⟨lt,nc⟩:=fwd i j edge; apply (ordered D s r lt nc).mpr
      have pre : P j → P i := fun h => ReflTransGen.head edge h
      have hi:=top i; dsimp only [r,n]; split_ifs <;> first | omega | tauto
    exact rx.not_gt ((ordered D s r xy non).mp (all r one same))
  · intro path r ri obs; apply (ordered D s r xy non).mpr
    have strict {i j} (h : M i j) : r i < r j :=
      (ordered D s r (fwd _ _ h).1 (fwd _ _ h).2).mp (obs _ _ h)
    have weak {u v} (p : ReflTransGen M u v) : r u ≤ r v := by
      induction p with | refl => rfl | tail _ h ih => exact ih.trans (strict h).le
    have le:=weak path
    exact lt_of_le_of_ne le (fun eq => xy.ne (congrArg s (ri eq)))


private theorem consOut {I G : Type*} [Group G] (i : I) (g : G) (p : List (I × G)) (c : G)
    (s : I → Bool) : output ((i,g)::p) c s = if s i then output p c s else g * output p c s := by
  cases h : s i <;> simp [output,h,mul_assoc]
private theorem clean {I G : Type*} [DecidableEq I] [Group G] (p : List (I × G)) (j : I)
    (fresh : j ∉ p.map Prod.fst) (c : G) :
    output p c (fun x => decide (x = j)) = output p c (fun _ => false) := by
  unfold output; have keep : p.filter (fun e => !(decide (e.1 = j))) = p := by
    apply List.filter_eq_self.mpr; intro e he
    have ne : e.1 ≠ j := fun h => fresh (h ▸ List.mem_map_of_mem he)
    simp [ne]
  simp [keep]

private theorem recover {I G : Type*} [DecidableEq I] [Group G] (p q : List (I × G)) (a b : G)
    (same : p.map Prod.fst = q.map Prod.fst) (distinct : (p.map Prod.fst).Nodup)
    (full : output p a (fun _ => false) = output q b (fun _ => false))
    (one : ∀ j ∈ p.map Prod.fst,
      output p a (fun x => decide (x = j)) = output q b (fun x => decide (x = j))) :
    p = q ∧ a = b := by
  induction p generalizing q with
  | nil => cases q with | nil => simpa [output] using full | cons => simp at same
  | cons e p ih => cases q with
    | nil => simp at same
    | cons y q =>
      obtain ⟨i,g⟩:=e; obtain ⟨j,h⟩:=y; obtain ⟨rfl,rest⟩:=List.cons.inj same
      obtain ⟨fresh,nd⟩:=List.nodup_cons.mp distinct
      have no : i ∉ q.map Prod.fst := rest ▸ fresh
      have tail:=one i (by simp); rw [consOut,consOut] at tail
      simp only [decide_true,↓reduceIte] at tail
      rw [clean p i fresh,clean q i no] at tail
      simp only [consOut,Bool.false_eq_true,↓reduceIte] at full
      have gh : g = h := mul_right_cancel (tail ▸ full)
      subst h
      have more x (mem : x ∈ p.map Prod.fst) := one x (List.mem_cons_of_mem _ mem)
      have eq:=ih q rest nd tail (fun x mem => by
        have xx:=more x mem; have ix : i ≠ x := fun e => fresh (e ▸ mem)
        simpa only [consOut,ix,decide_false,Bool.false_eq_true,↓reduceIte,mul_right_inj] using xx)
      exact ⟨congrArg ((i,g) :: ·) eq.1,eq.2⟩

/-- **Full and single-omission maps fix the instructions once their order is chosen.**
The names of a finite reversible word are distinct. Its entire unmodified output and the
normalized omitted effect for each named slot are prescribed in a group. For each proposed
order there is exactly one physical instruction list in that order together with a mandatory
calibration. The full and single-omission observations characterize this realization; changing
the proposed order does not by itself conflict with those observations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word transitions. The physical order-fiber uniqueness is local. Proved here. -/
theorem uniqueRealization {I G : Type*} [DecidableEq I] [Group G] (D : I → G) (E : G)
    (w : List I) (nd : w.Nodup) : ∃! z : List (I × G) × G, z.1.map Prod.fst = w ∧
      output z.1 z.2 (fun _ => false) = E ∧
        ∀ j ∈ w, output z.1 z.2 (fun x => decide (x = j)) = D j * E := by
  obtain ⟨p,t,names,obs⟩:=realize D E w
  have all : output p t (fun _ => false) = E := by simpa using obs (fun _ => false)
  have single j (mem : j ∈ w) : output p t (fun x => decide (x = j)) = D j * E := by
    have filt : w.filter (fun x => decide (x = j))=[j] := by
      have perm : (w.filter (fun x => decide (x = j))).Perm [j] := by
        apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr; intro i; simp; aesop
      exact List.perm_singleton.mp perm
    simp [obs,filt]
  refine ⟨(p,t),⟨names,all,single⟩,?_⟩; rintro ⟨q,b⟩ ⟨qn,full,one⟩
  have eq:=recover q p b t (qn.trans names.symm) (qn ▸ nd) (full.trans all.symm)
    (fun j h => (one j (qn ▸ h)).trans (single j (qn ▸ h)).symm)
  exact Prod.ext eq.1 eq.2

private theorem prior {I : Type*} [DecidableEq I] (l : List I) (nod : l.Nodup) :
    l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,n⟩:=List.nodup_cons.mp nod; apply List.pairwise_cons.mpr; constructor
    · intro b hb; have ne : a ≠ b := fun eq => fresh (eq ▸ hb); simp [List.idxOf_cons_ne _ ne]
    · apply (ih n).imp_of_mem; intro x y hx hy lt
      have ax : a ≠ x := fun eq => fresh (eq ▸ hx); have ay : a ≠ y := fun eq => fresh (eq ▸ hy)
      simp [List.idxOf_cons_ne _ ax,List.idxOf_cons_ne _ ay,lt]

/-- **A menu spanning every forward noncommutation forces every higher omission product.**
Two permutations of the same finite list of distinct named slots have their common
single-omission effects prescribed in a group. Each measured arrow runs forward in the first
word and compares noncommuting effects. The second word agrees on the double-omission output
of every measured arrow. If every forward noncommuting pair of slots in the reference word is
linked by a directed path of measured arrows, the products agree for every omitted subfamily.
The labels of an omitted subfamily are multiplied in the respective word orders. No commutation
is assumed for effects on different paths.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word order. The sparse-menu reconstruction of all dropouts is local. Proved here. -/
theorem allOrders {I G : Type*} [DecidableEq I] [Group G] (D : I → G) (w v : List I)
    (nw : w.Nodup) (nv : v.Nodup) (perm : w.Perm v) (M : I → I → Prop)
    (arrows : ∀ i j, M i j → w.idxOf i < w.idxOf j ∧ ¬Commute (D i) (D j))
    (obs : ∀ i j, M i j → pairRead D w.idxOf i j = pairRead D v.idxOf i j)
    (span : ∀ i ∈ w, ∀ j ∈ w, w.idxOf i < w.idxOf j → ¬Commute (D i) (D j) → ReflTransGen M i j) :
    ∀ s : I → Bool, ((w.filter s).map D).prod = ((v.filter s).map D).prod := by
  intro s
  let scaled:=fun i => if s i then D i else 1
  have read (l : List I) : (l.map scaled).prod = ((l.filter s).map D).prod := by
    induction l with | nil => rfl | cons a l ih => cases h : s a <;> simp [scaled,h,ih]
  rw [←read,←read]; apply compat scaled _ _ nw nv perm
  apply (prior w nw).imp_of_mem; intro i j hi hj lt
  by_cases ci : Commute (D i) (D j)
  · right; cases x : s i <;> cases y : s j <;> simp [scaled,x,y,ci]
  · left; have edge {x y} (xy : M x y) :=
      (ordered D w.idxOf v.idxOf (arrows _ _ xy).1 (arrows _ _ xy).2).mp (obs _ _ xy)
    have weak {a b} (q : ReflTransGen M a b) : v.idxOf a ≤ v.idxOf b := by
      induction q with | refl => rfl | tail _ h ih => exact ih.trans (edge h).le
    exact lt_of_le_of_ne (weak (span _ hi _ hj lt ci)) (fun eq =>
      lt.ne (congrArg w.idxOf ((List.idxOf_inj (perm.mem_iff.mp hi)).mp eq)))


/-- **Every symmetric conflict pattern occurs among reversible two-omission effects.**
On a finite roster prescribe an arbitrary symmetric irreflexive relation of pairs whose order
should matter. There is a reversible effect per name, acting on three-state coordinates for
ordered pairs of names, such that reversing a pair changes its product exactly on the
prescribed pairs. Consequently no extra graph restriction from group multiplication is needed
when applying the sparse path criterion. The construction is simultaneous for all pairs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite letter actions. The conflict-pattern realization is local. Proved here. -/
theorem conflictFamily {I : Type*} (E : I → I → Prop)
    (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬E i i) :
    ∃ D : I → (I × I → Equiv.Perm (Fin 3)), ∀ i j, ¬Commute (D i) (D j) ↔ E i j := by
  classical
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let D := fun (i : I) (p : I × I) =>
    if E p.1 p.2 then (if i=p.1 then a else if i=p.2 then b else 1) else 1
  refine ⟨D,fun i j => ?_⟩; constructor
  · intro no; by_contra neg; apply no; apply funext; rintro ⟨x,y⟩
    change D i (x,y)*D j (x,y)=D j (x,y)*D i (x,y)
    dsimp only [D]; split_ifs <;> first | simp | grind
  · intro e h; have ne : j≠i := fun same => irr i (same ▸ e)
    have t:=congrFun h.eq (i,j); change D i (i,j)*D j (i,j)=D j (i,j)*D i (i,j) at t
    simp only [D,e,ne,↓reduceIte] at t
    have no : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 :=
      by decide
    exact no t


private theorem basis {I : Type*} (s : I → ℕ) (inj : Function.Injective s) (R : I → I → Prop)
    (inc : ∀ i j, R i j → s i < s j) :
    let essential := fun x y => R x y ∧
      ¬ReflTransGen (fun a b => R a b ∧ (a,b)≠(x,y)) x y
    ∀ x y, R x y → ReflTransGen essential x y := by
  classical
  intro essential x y edge
  generalize eq : s y-s x=d
  induction d using Nat.strong_induction_on generalizing x y with
  | ind d ih =>
    by_cases keep : essential x y; · exact .single keep
    have other : ReflTransGen (fun a b => R a b ∧ (a,b)≠(x,y)) x y := by
      by_contra no; exact keep ⟨edge,no⟩
    have weak {a b} (p : ReflTransGen (fun u v => R u v ∧ (u,v)≠(x,y)) a b) : s a ≤ s b := by
      induction p with | refl => rfl | tail _ h hi => exact hi.trans (inc _ _ h.1).le
    have lift {z} (p : ReflTransGen (fun u v => R u v ∧ (u,v)≠(x,y)) x z) (lim : s z ≤ s y) :
        ReflTransGen essential x z := by
      induction p with
      | refl => exact .refl
      | @tail a b prev e step =>
        have ab:=inc _ _ e.1; have xa:=weak prev; have xy:=inc _ _ edge
        have diff : s b-s a<d := by
          by_contra! big; have aa : a=x := inj (by omega); have bb : b=y := inj (by omega)
          exact e.2 (Prod.ext aa bb)
        exact (step (ab.le.trans lim)).trans (ih _ diff _ _ e.1 rfl)
    exact lift other le_rfl

/-- **The irredundant forward double omissions are the unique minimum sufficient pair menu.**
On a finite roster with distinct reference ranks, the full action and the named normalized
single omissions are fixed. Only forward pairs of noncommuting effects are measured. Call a
forward noncommuting pair essential if, after its own arrow is removed, no path of other
forward noncommuting pairs still connects its endpoints. Every agreeing strict rival gives
the same read on every forward noncommuting pair precisely when the menu contains all these
essential pairs. Thus each one is necessary even if all other pairs can be measured, and the
essential pairs together suffice without any others. Commuting pairs need no measurement.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic actions. The irredundant physical omission menu is local. Proved here. -/
theorem minimum {I G : Type*} [Finite I] [Group G] (D : I → G) (s : I → ℕ)
    (inj : Function.Injective s) (M : I → I → Prop)
    (fwd : ∀ i j, M i j → s i < s j ∧ ¬Commute (D i) (D j)) :
    let R := fun i j => s i < s j ∧ ¬Commute (D i) (D j)
    (∀ x y, R x y → ∀ r : I → ℕ, Function.Injective r →
      (∀ i j, M i j → pairRead D s i j = pairRead D r i j) → pairRead D s x y = pairRead D r x y) ↔
    ∀ x y, R x y → ¬ReflTransGen (fun a b => R a b ∧ (a,b)≠(x,y)) x y → M x y := by
  intro R; constructor
  · intro all x y e needed; by_contra absent
    have path := (forces D s inj M fwd x y e.1 e.2).mp (all x y e)
    apply needed; apply ReflTransGen.mono (p:=fun a b => R a b ∧ (a,b)≠(x,y)) _ x y path
    intro a b measured; refine ⟨fwd a b measured,?_⟩
    rintro eq; obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq; exact absent measured
  · intro obs x y e; apply (forces D s inj M fwd x y e.1 e.2).mpr
    let Q:=fun a b => R a b ∧ ¬ReflTransGen (fun i j => R i j ∧ (i,j)≠(a,b)) a b
    have le : Q ≤ M := fun a b h => obs a b h.1 h.2
    exact ReflTransGen.mono le x y (basis s inj R (fun _ _ h => h.1) x y e)

end OmitOrder
