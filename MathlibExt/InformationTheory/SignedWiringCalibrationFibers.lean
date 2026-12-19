/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic

namespace InformationTheory
namespace SignedWiring

variable {I A J : Type*}

/-- The packet that the device given by a permutation $g$ of the wires and a flip pattern $f$
outputs on a packet $w$: output wire $i$ carries $w(g(i))$, inverted exactly when $f(i)$ is
true. -/
@[expose] public def act (g : Equiv.Perm I) (f w : I → Bool) (i : I) : Bool := w (g i) ^^ f i

/-- A wire signature records which probes change its bit relative to the reference packet. -/
@[expose] public def sig (z : I → Bool) (p : A → I → Bool) (i : I) (a : A) : Bool := p a i ^^ z i

/-- Take any two devices. Each routes input wire $g(i)$ to output wire $i$ for a permutation $g$,
then inverts the outputs in a fixed set. If their outputs agree on the reference packet $z$ and
on every pilot $u_a$, they also agree on every future packet $w_j$. -/
@[expose] public def controls (z : I → Bool) (u : A → I → Bool) (w : J → I → Bool) : Prop :=
  ∀ (g h : Equiv.Perm I) (f k : I → Bool), act g f z = act h k z →
    (∀ a, act g f (u a) = act h k (u a)) → ∀ j, act g f (w j) = act h k (w j)

private theorem criterion (z : I → Bool) (u : A → I → Bool) (w : J → I → Bool) :
    controls z u w ↔ ∀ i k, sig z u i = sig z u k → sig z w i = sig z w k := by
  classical
  constructor
  · intro hc i k he
    let g := Equiv.swap i k
    let f := fun l => z l ^^ z (g l)
    have hg (l : I) : sig z u (g l) = sig z u l := by
      by_cases hl : l=i
      · subst l; simpa [g] using he.symm
      by_cases hk : l=k
      · subst l; simpa [g] using he
      simp [g,Equiv.swap_apply_of_ne_of_ne hl hk]
    have hz : act g f z = act (Equiv.refl I) (fun _ => false) z := by
      funext l; simp [act,f,Bool.xor_left_comm]
    have hu (a : A) : act g f (u a) = act (Equiv.refl I) (fun _ => false) (u a) := by
      funext l
      have hh := congrFun (hg l) a
      dsimp [sig] at hh
      simp only [act,f,Equiv.refl_apply,Bool.xor_false]
      revert hh; cases z l <;> cases z (g l) <;> cases u a l <;> cases u a (g l) <;> decide
    funext j
    have hh := congrFun (hc _ _ _ _ hz hu j) i
    simp only [act,f,g,Equiv.swap_apply_left,Equiv.refl_apply,Bool.xor_false] at hh
    dsimp [sig]; revert hh; cases z i <;> cases z k <;> cases w j i <;> cases w j k <;> decide
  · intro hr g h f k hz hu j
    funext l
    have hbase := congrFun hz l
    have hu' : sig z u (g l)=sig z u (h l) := by
      funext a
      have ha := congrFun (hu a) l
      dsimp [act] at ha hbase
      dsimp [sig]; revert ha hbase
      cases f l <;> cases k l <;> cases z (g l) <;> cases z (h l) <;>
        cases u a (g l) <;> cases u a (h l) <;> decide
    have hj := congrFun (hr _ _ hu') j
    dsimp [act] at hbase ⊢; dsimp [sig] at hj
    revert hj hbase
    cases f l <;> cases k l <;> cases z (g l) <;> cases z (h l) <;>
      cases w j (g l) <;> cases w j (h l) <;> decide

/-- Distinct future signatures carried by wires with one given calibration signature. -/
@[expose] public noncomputable def keys [Fintype I] (z : I → Bool) (u : A → I → Bool)
    (w : J → I → Bool) (s : A → Bool) : Finset (J → Bool) := by
  classical
  exact (Finset.univ.filter fun i => sig z u i=s).image (sig z w)

private theorem memKeys [Fintype I] (z : I → Bool) (u : A → I → Bool) (w : J → I → Bool)
    (s : A → Bool) (v : J → Bool) : v ∈ keys z u w s ↔ ∃ i, sig z u i=s ∧ sig z w i=v := by
  classical
  simp [keys]

private theorem pilot {m : ℕ} [Fintype I] (z : I → Bool) (u : A → I → Bool)
    (w : J → I → Bool) : (∃ p : Fin m → I → Bool, controls z (Sum.elim u p) w) ↔
    ∀ s, (keys z u w s).card ≤ 2^m := by
  classical
  constructor
  · rintro ⟨p,hp⟩ s
    have reps (v : ↥(keys z u w s)) := (memKeys z u w s v.val).mp v.property
    choose rep hrs hrw using reps
    let tag := fun v : ↥(keys z u w s) => sig z p (rep v)
    have inj : Function.Injective tag := by
      intro v t he
      have hx : sig z (Sum.elim u p) (rep v) = sig z (Sum.elim u p) (rep t) := by
        funext a
        cases a with
        | inl a => exact congrFun ((hrs v).trans (hrs t).symm) a
        | inr a => exact congrFun he a
      exact Subtype.ext ((hrw v).symm.trans (((criterion ..).mp hp _ _ hx).trans (hrw t)))
    simpa using Fintype.card_le_of_injective tag inj
  · intro h
    have codes (s : A → Bool) : Nonempty (↥(keys z u w s) ↪ (Fin m → Bool)) :=
      Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h s)
    let label (i : I) := (codes (sig z u i)).some ⟨sig z w i,(memKeys ..).mpr ⟨i,rfl,rfl⟩⟩
    let p := fun a i => label i a ^^ z i
    refine ⟨p,(criterion ..).mpr ?_⟩
    intro i k hfull
    have hu : sig z u i = sig z u k := funext fun a => congrFun hfull (Sum.inl a)
    have hl : label i=label k := by
      funext a
      simpa [sig,p,Bool.xor_assoc] using congrFun hfull (Sum.inr a)
    have aux (s t : A → Bool) (eq : s = t) (v u' : J → Bool) (hv : v ∈ keys z u w s)
        (ht : u' ∈ keys z u w t) : (codes s).some ⟨v,hv⟩ = (codes t).some ⟨u',ht⟩ → v=u' := by
      subst t
      exact fun e => congrArg Subtype.val ((codes s).some.injective e)
    exact aux _ _ hu _ _ _ _ hl


end SignedWiring

open SignedWiring in
/-- **The largest unresolved collection of future wire signatures prices additional pilots.**
A packet has finitely many binary wires. Every device uses a fixed permutation of those wires
and may invert any subset of its outputs. A reference packet and a family of pilots are known,
as is a bank of future packets. There exist $m$ additional, freely chosen binary pilots such that
agreement of any two devices on the reference and all pilots guarantees agreement on the entire
bank if and only if each old signature class contains at most $2^m$ distinct future signatures.
Both signatures compare each wire to its bit in the reference. Only wires with the specified
old signature count, and repeated future signatures count once.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, Exercise IV.12, p. 464, for coordinatewise binary additive noise only.
Proved here: calibration against an unknown permutation with fixed wire flips and the exact
extra-pilot budget for a specified future bank.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. -/
public theorem signed_wiring_calibration_fibers {I A J : Type*} [Fintype I] (m : ℕ)
    (z : I → Bool) (u : A → I → Bool) (w : J → I → Bool) :
    (∃ p : Fin m → I → Bool, controls z (Sum.elim u p) w) ↔
      ∀ s, (keys z u w s).card ≤ 2^m := pilot z u w

end InformationTheory
