/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! # What multiple lag readings reveal about a reversible transition -/

@[expose] public section
namespace LagPower

/-- **Two lag readings determine exactly the transition power at their greatest common divisor.**
The candidate state permutations need not commute with each other. With a known
period, include that period among the observed lags. An effective lag of one then
identifies the step; otherwise a nonzero rotation of a clock of that period is
invisible at both lags. All these statements allow either sampled lag to vanish.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions. The reversible sampling inverse is local. Proved here. -/
theorem observe {Q : Type*} (f g : Equiv.Perm Q) (a b M : Nat) (pos : 0 < M)
    (pf : f ^ M = 1) (pg : g ^ M = 1) :
    let d := (a.gcd b).gcd M
    ((f^a=g^a ∧ f^b=g^b) ↔ f^(a.gcd b)=g^(a.gcd b)) ∧
      ((f^a=g^a ∧ f^b=g^b) ↔ f^d=g^d) ∧
      (d=1 → f^a=g^a → f^b=g^b → f=g) ∧
      (1<d → ∃ t : Nat,0<t ∧ t<M ∧ M ∣ t*a ∧ M ∣ t*b) := by
  intro d
  have gcd' (x y : Nat) : (f^x=g^x ∧ f^y=g^y) ↔ f^(x.gcd y)=g^(x.gcd y) := by
    have bez (p : Equiv.Perm Q) : p^(x.gcd y)=(p^x)^(x.gcdA y)*(p^y)^(x.gcdB y) := by
      rw [←zpow_natCast p (x.gcd y),Nat.gcd_eq_gcd_ab,zpow_add,zpow_mul,zpow_mul,
        zpow_natCast,zpow_natCast]
    constructor
    · rintro ⟨h,k⟩; rw [bez f,bez g,h,k]
    · intro eq; have inherit' (j : Nat) (dv : x.gcd y ∣ j) : f^j=g^j := by
        obtain ⟨z,rfl⟩ := dv; rw [pow_mul,pow_mul,eq]
      exact ⟨inherit' _ (Nat.gcd_dvd_left ..),inherit' _ (Nat.gcd_dvd_right ..)⟩
  have all' : (f^a=g^a ∧ f^b=g^b) ↔ f^d=g^d := by
    rw [gcd' a b]; exact ⟨fun h => (gcd' _ _).1 ⟨h,pf.trans pg.symm⟩,fun h => ((gcd' _ _).2 h).1⟩
  refine ⟨gcd' a b,all',fun one l r => by simpa [one] using all'.1 ⟨l,r⟩,?_⟩
  intro big; have dm : d ∣ M := Nat.gcd_dvd_right ..
  have divs j (h : d ∣ j) : M ∣ M/d*j := by
    obtain ⟨u,rfl⟩ := h; refine ⟨u,?_⟩; rw [←Nat.mul_assoc,Nat.div_mul_cancel dm]
  exact ⟨M/d,Nat.div_pos (Nat.le_of_dvd pos dm) (by omega),Nat.div_lt_self pos big,
    divs a ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)),
    divs b ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))⟩

end LagPower
