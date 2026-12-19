/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Identifying states of a bank of equal-length cycles -/

@[expose] public section
namespace CycleSense
open Finset

/-- **The trace from phase $s$ reads all labels over one full revolution.**
A unary step advances the phase by one while leaving its component unchanged.
The clock ranges over residues modulo the common positive cycle length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic states and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic state runs. The cyclic sensor is local. Defined here. -/
def trace {A : Type*} {p : Nat} (w : ZMod p → A) (s : ZMod p) (t : ZMod p) := w (s+t)

/-- **An orbit is the set of traces obtained by starting a component at every phase.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic states and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic runs. The sensor observations are local. Defined here. -/
def orbit {A : Type*} [DecidableEq A] {p : Nat} [NeZero p] (w : ZMod p → A) :=
  univ.image (trace w)

/-- **Free necklaces are rotation orbits in which the starting phases all give different traces.**
An element records the whole orbit rather than an arbitrarily chosen starting phase.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic states and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
state transitions. This orbit classification is local. Defined here. -/
abbrev Necklace (A : Type*) [DecidableEq A] (p : Nat) [NeZero p] :=
  {S : Finset (ZMod p → A) // ∃ w,Function.Injective (trace w) ∧ orbit w=S}

/-- **Identifying sensor tables choose different free necklaces and one phase in each.**
A table labels every state in each named component. It identifies an unknown state
when a revolution of labels determines the component and initial phase jointly.
The falling factorial counts the injective choice of free orbits and the power counts
the independent starting phases. An empty bank has one table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic states and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The sensor capacity is local. Proved here. -/
theorem capacity (I A : Type*) [Fintype I] [Finite A] [DecidableEq A] (p : Nat) [NeZero p] :
    let identifies := fun (f : I → ZMod p → A) => Function.Injective
      (fun q : I × ZMod p => trace (f q.1) q.2)
    (∀ f,identifies f ↔ (∀ i,Function.Injective (trace (f i))) ∧
        Function.Injective (fun i => orbit (f i))) ∧
      Nat.card {f // identifies f}=
        (Nat.card (Necklace A p)).descFactorial (Fintype.card I)*p^(Fintype.card I) := by
  classical
  let _ := Fintype.ofFinite A
  intro identifies
  have shifted (w : ZMod p → A) (s) : orbit (trace w s)=orbit w := by
    ext v; simp only [orbit,mem_image,mem_univ,true_and]; constructor
    · rintro ⟨t,rfl⟩; exact ⟨s+t,by funext u; simp [trace,add_assoc]⟩
    · rintro ⟨t,rfl⟩; exact ⟨t-s,by funext u; simp [trace,←add_assoc]⟩
  have mem0 (w : ZMod p → A) : w ∈ orbit w := mem_image.mpr ⟨0,mem_univ _,by ext t; simp [trace]⟩
  have test (f : I → ZMod p → A) : identifies f ↔ (∀ i,Function.Injective (trace (f i))) ∧
      Function.Injective (fun i => orbit (f i)) := by
    constructor
    · intro h; constructor
      · intro i s t e; exact congrArg Prod.snd (@h (i,s) (i,t) e)
      · intro i j e; change orbit (f i)=orbit (f j) at e
        have m : f i ∈ orbit (f j) := e ▸ mem0 (f i)
        obtain ⟨t,_,eq⟩ := mem_image.mp m
        have zero : trace (f i) 0=f i := by funext u; simp [trace]
        exact congrArg Prod.fst (@h (i,0) (j,t) (zero.trans eq.symm))
    · rintro ⟨free,diff⟩ ⟨i,s⟩ ⟨j,t⟩ e
      have same : i=j := diff ((shifted _ s).symm.trans ((congrArg orbit e).trans (shifted _ t)))
      subst j; exact Prod.ext rfl (free i e)
  let N := Necklace A p
  let base (c : N) := c.property.choose
  have free (c : N) : Function.Injective (trace (base c)) := c.property.choose_spec.1
  have classOf (c : N) : orbit (base c)=c.val := c.property.choose_spec.2
  let X := (I ↪ N) × (I → ZMod p); let Y := {f // identifies f}
  let enc (k : X) (i : I) := trace (base (k.1 i)) (k.2 i)
  have imageClass (k : X) (i) : orbit (enc k i)=(k.1 i).val := (shifted ..).trans (classOf _)
  have legal (k : X) : identifies (enc k) := by
    refine (test _).2 ⟨?_,?_⟩
    · intro i s t e; apply add_left_cancel (a:=k.2 i); apply free (k.1 i)
      funext u; simpa only [enc,trace,add_assoc] using congrFun e u
    · intro i j e; apply k.1.injective; apply Subtype.ext; simpa only [imageClass] using e
  let send (k : X) : Y := ⟨enc k,legal k⟩
  have bij : Function.Bijective send := by
    constructor
    · intro a b eq; have rows := congrArg Subtype.val eq
      have e : a.1=b.1 := by
        apply Function.Embedding.ext; intro i; apply Subtype.ext
        have z := congrArg orbit (congrFun rows i); simpa only [send,imageClass] using z
      apply Prod.ext e; funext i; apply free (a.1 i)
      have z := congrFun rows i; change trace (base (a.1 i)) _=trace (base (b.1 i)) _ at z
      rwa [←e] at z
    · rintro ⟨f,good⟩; obtain ⟨fr,inj⟩ := (test f).1 good
      let choose (i : I) : N := ⟨orbit (f i),f i,fr i,rfl⟩
      let use : I ↪ N := ⟨choose,fun _ _ eq => inj (congrArg Subtype.val eq)⟩
      have hit (i) : ∃ s,trace (base (use i)) s=f i := by
        have m := mem0 (f i); change f i ∈ (use i).val at m; rw [←classOf] at m
        simpa [orbit] using m
      exact ⟨(use,fun i => (hit i).choose),Subtype.ext (funext (fun i => (hit i).choose_spec))⟩
  refine ⟨test,?_⟩; rw [←Nat.card_congr (Equiv.ofBijective send bij)]
  simp [X,N,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,ZMod.card]

/-- **For Boolean sensors, a revolution distinguishes exactly the distinct DFA right languages.**
Give each cycle the unary successor step and mark a state accepting exactly when its
sensor is true. The choice of a distinguished start does not change this comparison
between two arbitrary states of the machine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic states and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
DFA acceptance from a state. Proved here. -/
theorem unary {I : Type*} {p : Nat} [NeZero p] (f : I → ZMod p → Bool) (start : I × ZMod p) :
    let M : DFA Unit (I × ZMod p) := ⟨fun q _ => (q.1,q.2+1),start,{q | f q.1 q.2=true}⟩
    ∀ a b : I × ZMod p,M.acceptsFrom a=M.acceptsFrom b ↔ trace (f a.1) a.2=trace (f b.1) b.2 := by
  intro M
  have run (q : I × ZMod p) (w : List Unit) : M.evalFrom q w=(q.1,q.2+w.length) := by
    induction w generalizing q with
    | nil => simp
    | cons u w ih =>
      rw [DFA.evalFrom_cons,ih]; dsimp [M]; simp [add_assoc,add_comm (1 : ZMod p)]
  intro a b; constructor
  · intro e; funext t; have h := Set.ext_iff.mp e (List.replicate t.val ())
    change M.evalFrom a (List.replicate t.val ()) ∈ M.accept ↔
      M.evalFrom b (List.replicate t.val ()) ∈ M.accept at h
    simp only [run,List.length_replicate,ZMod.natCast_zmod_val] at h
    change (f a.1 (a.2+t)=true ↔ f b.1 (b.2+t)=true) at h
    exact Bool.eq_iff_iff.mpr h
  · intro e; ext w; rw [DFA.mem_acceptsFrom,DFA.mem_acceptsFrom,run,run]
    change (trace (f a.1) a.2 w.length=true ↔ trace (f b.1) b.2 w.length=true); rw [e]

end CycleSense
