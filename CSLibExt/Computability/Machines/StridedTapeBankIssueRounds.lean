/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Parallel issue for strided tape addresses -/

@[expose] public section
namespace BankIssue

/-- **A legal issue table never gives two different requests the same bank and round.**
Requests are positional, even when the given bank map has a single value. A budget
of zero permits exactly the empty request batch.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head access, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
access to addressed cells. The bank model is local. Defined here. -/
def Legal {I B : Type*} (bank : I → B) {T : Nat} (issue : I → Fin T) :=
  ∀ i j,bank i=bank j → issue i=issue j → i=j

/-- **The legal issue tables factor as independent injections into the round labels.**
Different banks can serve requests concurrently, and empty banks impose no condition.
The falling factorial for an overloaded bank automatically gives count zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head access, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed cells, not this capacity law. Proved here. -/
theorem population {I B : Type*} [Finite I] [Fintype B] (bank : I → B) (T : Nat) :
    Nat.card {f : I → Fin T // Legal bank f}=
      ∏ b : B,T.descFactorial (Nat.card {i // bank i=b}) := by
  classical
  let _ := Fintype.ofFinite I
  let X := {f : I → Fin T // Legal bank f}; let Y := (b : B) → {i // bank i=b} ↪ Fin T
  let e : X ≃ Y := {
    toFun := fun f b => ⟨fun i => f.val i.val,fun i j h =>
      Subtype.ext (f.property i j (i.property.trans j.property.symm) h)⟩
    invFun := fun g => ⟨fun i => g (bank i) ⟨i,rfl⟩,by
      intro i j be h
      have subst (b : B) (e : bank j=b) : g (bank j) ⟨j,rfl⟩=g b ⟨j,e⟩ := by subst b; rfl
      have eq : g (bank i) ⟨i,rfl⟩=g (bank i) ⟨j,be.symm⟩ := h.trans (subst _ be.symm)
      exact congrArg Subtype.val ((g _).injective eq)⟩
    left_inv := fun _ => rfl
    right_inv := by intro g; funext b; ext i; obtain ⟨i,rfl⟩ := i; rfl }
  rw [Nat.card_congr e]; simp [Y,Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_embedding_eq]

/-- **A strided batch fits when its size is at most the budget times the bank orbit length.**
Number the banks modulo $b>0$ and map request $i$ to the offset plus $s i$ modulo
$b$. In $T$ rounds one can serve at most $T(b/\gcd(b,s))$ requests. Assigning the
quotient of the request index by the orbit length attains that capacity for every
batch size, including a last incomplete round and stride zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head access, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape positions. The parallel issue criterion is local. Proved here. -/
theorem capacity (n b s a T : Nat) (hb : 0 < b) :
    let p := b/b.gcd s; let bank := fun i : Fin n => (a+s*i.val)%b
    (∃ f : Fin n → Fin T,Legal bank f) ↔ n ≤ T*p := by
  intro p bank
  let g := b.gcd s
  have gb : g*p=b := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gs : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hp : 0 < p := Nat.div_gcd_pos_of_pos_left s hb
  have key (i j : Fin n) : bank i=bank j ↔ i.val ≡ j.val [MOD p] := by
    change a+s*i.val ≡ a+s*j.val [MOD b] ↔ _; constructor
    · intro e; exact ((Nat.ModEq.refl a).add_left_cancel e).cancel_left_div_gcd hb
    · intro e; apply Nat.ModEq.add_left a
      have k := (e.mul_left (s/g)).mul_left' g
      simpa only [gb,←Nat.mul_assoc,gs] using k
  constructor
  · rintro ⟨f,ok⟩; let code (i : Fin n) : Fin T × Fin p := (f i,⟨i.val%p,Nat.mod_lt _ hp⟩)
    have inj : Function.Injective code := by
      intro i j h; exact ok i j ((key i j).2 (congrArg (fun z : Fin T × Fin p => z.2.val) h))
        (congrArg Prod.fst h)
    simpa using Fintype.card_le_of_injective code inj
  · intro size
    let f (i : Fin n) : Fin T := ⟨i.val/p,(Nat.div_lt_iff_lt_mul hp).2 (i.isLt.trans_le size)⟩
    refine ⟨f,?_⟩; intro i j h e
    have div : i.val/p=j.val/p := congrArg Fin.val e
    have rem : i.val%p=j.val%p := (key i j).1 h
    apply Fin.ext; calc i.val = p*(i.val/p)+i.val%p := (Nat.div_add_mod ..).symm
                        _ = j.val := by rw [div,rem,Nat.div_add_mod]

end BankIssue
