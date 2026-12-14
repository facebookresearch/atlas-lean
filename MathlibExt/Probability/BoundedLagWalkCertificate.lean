/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Bounded walks certify every universally forced lag

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan treats finite walk transition powers. The
bounded time-graph criterion and separating finite update pair are local.
-/

@[expose] public section

namespace MathlibExt.Probability.BoundedLagWalkCertificate
open Function Relation

private abbrev Site (n : ℕ) := Fin (n+1)
private abbrev Tape (n : ℕ) := Option (Site n × Bool)

private def run {n : ℕ} (c : Site n → Bool) (t : ℕ) : Tape n → Tape n
  | none => none
  | some (i,b) => if h : i.val+t ≤ n then
      let j : Site n := ⟨i.val+t,by omega⟩
      some (j,(b ^^ c i) ^^ c j)
    else none

private theorem runZero {n : ℕ} (c : Site n → Bool) (x : Tape n) : run c 0 x=x := by
  rcases x with _|⟨i,b⟩
  · rfl
  · simp [run,show i.val≤n by omega]

private theorem tick {n : ℕ} (c : Site n → Bool) (t : ℕ) (x : Tape n) :
    run c 1 (run c t x)=run c (t+1) x := by
  rcases x with _|⟨i,b⟩
  · rfl
  · by_cases inside : i.val+t≤n
    · let j : Site n := ⟨i.val+t,by omega⟩
      change run c 1 (if h : i.val+t≤n then some (_,_) else none) = _
      rw [dite_eq_left inside]
      by_cases next : i.val+t+1≤n
      · have e : i.val+(t+1)≤n := by omega
        simp only [run,dite_eq_left next,dite_eq_left e,Option.some.injEq,Prod.mk.injEq]
        refine ⟨rfl,?_⟩
        cases c i <;> cases c j <;> simp_all <;> rfl
      · have e : ¬i.val+(t+1)≤n := by omega
        simp [run,next,e]
    · have e : ¬i.val+(t+1)≤n := by omega
      simp [run,inside,e]

private theorem iter {n : ℕ} (c : Site n → Bool) (t : ℕ) : (run c 1)^[t]=run c t := by
  induction t with
  | zero => exact funext (fun x ↦ (runZero c x).symm)
  | succ t ih => funext x; rw [iterate_succ_apply',ih,tick]

/-- **Bounded lag walks decide exactly which endpoint horizons are forced by earlier surveys.**
Fix a target horizon $n$ and any finite set of surveyed lag lengths. Join times inside
$0,\ldots,n$ when their forward difference is a surveyed lag; steps in a certificate
may traverse these links in either direction. If the endpoints are connected, equality
of the surveyed powers of two updates forces equality at $n$ in any monoid, without
invertibility or commutation between the updates. Conversely, if no such bounded walk
exists, two deterministic finite transitions on two bit copies of the $n+1$ times and
one absorbing state agree on *every* surveyed lag from *every* start yet differ at $n$.
This includes surveyed lags exceeding $n$. Thus agreement of full transition tables,
not merely one starting trajectory, does not rescue a missing certificate. Taking an
unrestricted integer combination of the known lags can incorrectly leave the time range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan considers powers of a finite walk
transition matrix. The bounded-lag certification and finite indistinguishable-update construction
are local. -/
theorem certificate {M : Type*} [Monoid M] (n : ℕ) (S : Finset ℕ) :
    let edge := fun i j : Fin (n+1) ↦ ∃ s∈S,j.val=i.val+s
    let connected := EqvGen edge (0 : Fin (n+1)) (Fin.last n)
    (connected → ∀ a b : M,(∀ s∈S,a^s=b^s) → a^n=b^n) ∧
      (¬connected → ∃ f g : Option (Fin (n+1) × Bool) → Option (Fin (n+1) × Bool),
        (∀ s∈S,f^[s]=g^[s]) ∧ f^[n]≠g^[n]) := by
  classical
  intro edge connected
  constructor
  · intro path a b survey
    let hybrid := fun i : Site n ↦ a^i.val*b^(n-i.val)
    have changeAt {i j : Site n} (e : edge i j) : hybrid i=hybrid j := by
      obtain ⟨s,hs,add⟩ := e; dsimp only [hybrid]
      have d : n-i.val=s+(n-j.val) := by omega
      rw [d,pow_add,←survey s hs,←mul_assoc,←pow_add,add]
    have walk {i j : Site n} (h : EqvGen edge i j) : hybrid i=hybrid j := by
      induction h with
      | rel i j e => exact changeAt e
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    simpa [hybrid] using (walk path).symm
  · intro no
    let c := fun i : Site n ↦ decide (EqvGen edge 0 i)
    let z := fun _ : Site n ↦ false
    have start : c 0=true := by simp [c,EqvGen.refl]
    have stop : c (Fin.last n)=false := by simpa [c] using no
    have same {i j : Site n} (e : edge i j) : c i=c j := by
      have r := EqvGen.rel _ _ e
      have iffPath : EqvGen edge 0 i ↔ EqvGen edge 0 j :=
        ⟨fun h ↦ EqvGen.trans _ _ _ h r,fun h ↦ EqvGen.trans _ _ _ h (EqvGen.symm _ _ r)⟩
      simp only [c,iffPath]
    refine ⟨run c 1,run z 1,?_,?_⟩
    · intro s hs; rw [iter,iter]; funext x; rcases x with _|⟨i,b⟩
      · rfl
      · by_cases h : i.val+s≤n
        · let j : Site n := ⟨i.val+s,by omega⟩
          have eq := same (i:=i) (j:=j) ⟨s,hs,rfl⟩
          simp only [run,dite_eq_left h]
          change some (j,(b ^^ c i) ^^ c j) =
            some (j,(b ^^ false) ^^ false)
          simp [eq]
        · simp [run,h]
    · rw [iter,iter]; intro e
      have witness := congrFun e (some (0,false))
      simp only [run,Fin.val_zero,Nat.zero_add,le_rfl,dite_true] at witness
      change some (Fin.last n,(false ^^ c 0) ^^ c (Fin.last n)) =
        some (Fin.last n,false) at witness
      simp [start,stop] at witness

end MathlibExt.Probability.BoundedLagWalkCertificate
