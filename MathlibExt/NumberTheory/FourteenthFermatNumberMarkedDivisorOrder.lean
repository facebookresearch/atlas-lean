/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum

/-! # A marked divisor of the fourteenth Fermat number -/

namespace MetaMathlibExt

/-- **The marked 54-digit divisor of the fourteenth Fermat number gives order 32768.**
For the divisor $q=116928085873074369829035993834596371340386703423373313$ of $F_{14}=2^{2^{14}}+1$,
the half-power $2^{16384}$ is $-1$ modulo $q$. Thus $2$ has exact order $32768$ in the unit group.
This does not require $q$ to be prime.

Source: K. Conrad, [*Fermat’s test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermattest.pdf),
Example 2.9, p. 3. The factor is from the source; the exact order certificate is derived here. -/
public theorem fourteenth_fermat_number_marked_divisor_order :
    let q : ℕ := 116928085873074369829035993834596371340386703423373313
    1 < q ∧ q < Nat.fermatNumber 14 ∧ q ∣ Nat.fermatNumber 14 ∧ ¬(Nat.fermatNumber 14).Prime ∧
    ∃ u : (ZMod q)ˣ, (u : ZMod q) = 2 ∧ (u : ZMod q)^16384 = -1 ∧ orderOf u = 32768 := by
  let q : ℕ := 116928085873074369829035993834596371340386703423373313
  have D : q ∣ Nat.fermatNumber 14 := by decide +kernel
  have L : q < Nat.fermatNumber 14 := by decide +kernel
  let u := ZMod.unitOfCoprime (n:=q) 2 (by decide +kernel)
  have U : (u : ZMod q)=2 := rfl
  have V : (u : ZMod q)^16384= -1 := by rw [U]; decide +kernel
  refine ⟨by decide +kernel,L,D,Nat.not_prime_of_dvd_of_lt D (by decide +kernel) L,u,U,V,?_⟩
  apply orderOf_eq_prime_pow (p:=2) (n:=14)
  · intro h; have a := congrArg Units.val h
    change (u:ZMod q)^16384=1 at a; rw [V] at a
    exact (by decide +kernel : (-1:ZMod q)≠1) a
  · apply Units.ext; change (u:ZMod q)^32768=1
    rw [show 32768=16384*2 by decide,pow_mul,V]; ring

end MetaMathlibExt
