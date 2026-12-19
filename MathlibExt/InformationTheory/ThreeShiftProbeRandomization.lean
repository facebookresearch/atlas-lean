/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

namespace InformationTheory
open Finset


/-- **Three delay probes force two different kinds of cyclic binary pilots.**
Sample a uniform phase in a finite nonempty collection of cyclic pilots, with successor
permutation $s$ and a bit at each phase. To distinguish a pilot from a delay of one, two or
three steps, use the mismatch fraction at that delay. All three fractions are at least two
thirds exactly when every four-bit sliding window is balanced and one third of phases start
an alternating four-bit window. Whenever the three guarantees hold, the alternating phases
form a nonempty proper invariant set: no single orbit can meet them. A mixture can, by
putting mass one third on an alternating pilot and the rest on a cyclic doublet pilot.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.12, p. 464, poses a binary channel with memory.
Proved here: the equality and orbit obstruction for one pilot tested against three delays.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_shift_probe_randomization {I : Type*} [Fintype I] [Nonempty I]
    (s : Equiv.Perm I) (f : I → Bool) :
    let S := fun g : I → ℕ => ∑ i,g i
    let e := fun x y : Bool => if x=y then 0 else 1
    let a := fun i => f (s i); let b := fun i => a (s i); let c := fun i => b (s i)
    let n := Fintype.card I
    let ok := 2*n≤3*S (fun i => e (f i) (a i)) ∧ 2*n≤3*S (fun i => e (f i) (b i)) ∧
      2*n≤3*S (fun i => e (f i) (c i))
    let bal := fun i => (f i).toNat+(a i).toNat+(b i).toNat+(c i).toNat=2
    let alt := fun i => f i≠a i ∧ f i=b i ∧ a i=c i
    (ok ↔ (∀ i,bal i) ∧ 3*S (fun i => if alt i then 1 else 0)=n) ∧
      (ok → (∀ i,alt (s i) ↔ alt i) ∧ (∃ i,alt i) ∧ ∃ i,¬alt i) := by
  classical
  intro S e a b c n ok bal alt
  let D := fun i => e (f i) (a i)+e (f i) (b i)+e (f i) (c i)+
    e (a i) (b i)+e (a i) (c i)+e (b i) (c i)
  have sh (v : I → ℕ) : S (fun i => v (s i))=S v :=
    Finset.sum_equiv s (fun _ => by simp) (fun _ _ => rfl)
  have shift₁ : S (fun i => e (a i) (b i))=S (fun i => e (f i) (a i)) := sh (fun i => e (f i) (a i))
  have shift₂ : S (fun i => e (b i) (c i))=S (fun i => e (a i) (b i)) := sh (fun i => e (a i) (b i))
  have shift₃ : S (fun i => e (a i) (c i))=S (fun i => e (f i) (b i)) := sh (fun i => e (f i) (b i))
  have total : S D=3*S (fun i => e (f i) (a i))+2*S (fun i => e (f i) (b i))+
      S (fun i => e (f i) (c i)) := by
    dsimp only [D,S] at *; simp only [sum_add_distrib,shift₁,shift₂,shift₃]; omega
  have loc i : D i≤4 ∧ (D i=4 ↔ bal i) ∧ (bal i →
      e (f i) (b i)+(if alt i then 1 else 0)=1) := by
    dsimp only [D,e,bal,alt]; cases f i <;> cases a i <;> cases b i <;> cases c i <;> decide
  have const (k : ℕ) : S (fun _ => k)=n*k := by simp [S,n]
  have period (h : ∀ i,bal i) i : c (s i)=f i := by
    have u := h i; have v := h (s i)
    change (a i).toNat+(b i).toNat+(c i).toNat+(c (s i)).toNat=2 at v
    change (f i).toNat+(a i).toNat+(b i).toNat+(c i).toNat=2 at u
    have eq : (c (s i)).toNat=(f i).toNat := by omega
    cases u₀ : c (s i) <;> cases v₀ : f i <;> simp [u₀,v₀] at eq ⊢
  have cover (h : ∀ i,bal i) :
      S (fun i => e (f i) (b i))+S (fun i => if alt i then 1 else 0)=n := by
    dsimp only [S]; rw [←sum_add_distrib]
    simpa [n] using sum_congr (s₁:=univ) rfl (fun i _ => (loc i).2.2 (h i))
  have good : ok ↔ (∀ i,bal i) ∧ 3*S (fun i => if alt i then 1 else 0)=n := by
    constructor
    · rintro ⟨v,w,k⟩
      have ub : S D≤n*4 := (const 4) ▸ (sum_le_sum fun i _ => (loc i).1)
      have eq : S D=n*4 := by omega
      have h : ∀ i,bal i := by
        intro i; apply (loc i).2.1.mp; by_contra! l
        have strict : S D<S (fun _ => 4) := sum_lt_sum (fun i _ => (loc i).1)
          ⟨i,mem_univ _,lt_of_le_of_ne (loc i).1 l⟩
        rw [const,eq] at strict; omega
      exact ⟨h,by have v := cover h; omega⟩
    · rintro ⟨h,ha⟩; have t := cover h
      have eq : S D=n*4 := by
        rw [←const]; apply sum_congr rfl; intro i _; exact (loc i).2.1.mpr (h i)
      have er : S (fun i => e (f i) (c i))=S (fun i => e (f i) (a i)) := by
        rw [←sh (fun i => e (f i) (c i))]; apply sum_congr rfl; intro i _
        change e (a i) (c (s i))=e (f i) (a i); rw [period h i]; simp only [e,eq_comm]
      dsimp only [ok]; omega
  refine ⟨good,?_⟩; intro h; obtain ⟨hb,ht⟩ := good.mp h
  have np : 0<n := Fintype.card_pos
  constructor
  · intro i; have u := hb i; have four := period hb i
    change (a i≠b i ∧ a i=c i ∧ b i=c (s i)) ↔ _; rw [four]; dsimp only [bal] at u
    dsimp only [alt]; cases f i <;> cases a i <;> cases b i <;> cases c i <;> decide +revert
  · constructor
    · by_contra! no; simp [no,S] at ht; omega
    · by_contra! all; simp [all,S,n] at ht

end InformationTheory
