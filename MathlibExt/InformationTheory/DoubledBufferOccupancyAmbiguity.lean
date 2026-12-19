/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Doubling a finite buffer identifies traffic odds per block, not the hidden block size.**
A queue with levels $0,\ldots,n-1$ has stationary mass proportional to $r^i$ at level $i$,
where $n>0$ and $r>0$. A reading is the level times an unknown positive gain, plus independent
instrument noise with the same mean and variance in both settings. Double the number of levels
and record only the increments of the readout mean and variance. Two queue models have the
same increments exactly when their gain times the original number of levels agrees and their
traffic ratios raised to those respective numbers of levels agree. This includes traffic
ratio one and the single-level starting buffer.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175, asks about a geometric entropy bound. Proved here:
the exact ambiguity of the two capacity-dependent readout moments for truncated geometric laws.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem doubled_buffer_occupancy_ambiguity (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (r s g G : ℝ) (rp : 0 < r) (sp : 0 < s) (gp : 0 < g) (Gp : 0 < G) :
    let Z := fun (p : ℝ) (k : ℕ) => ∑ i∈range k,p^i
    let A := fun (p a : ℝ) (k : ℕ) => ∑ i∈range k,p^i*(a*i)
    let B := fun (p a : ℝ) (k : ℕ) => ∑ i∈range k,p^i*(a*i)^2
    let M := fun p a k => A p a k/Z p k
    let V := fun p a k => B p a k/Z p k-(M p a k)^2
    let obs := fun p a k => (M p a (k+k)-M p a k,V p a (k+k)-V p a k)
    obs r g n=obs s G m ↔ g*n=G*m ∧ r^n=s^m := by
  intro Z A B M V obs
  have form p a k (hp : 0<p) (hk : 0<k) : obs p a k=
      ((a*k)*(p^k)/(1+p^k),(a*k)^2*(p^k)/(1+p^k)^2) := by
    let z := p^k; let h := a*(k:ℝ); have zp : 0<z := pow_pos hp _
    have Zp : 0<Z p k := Finset.sum_pos (fun i _ => pow_pos hp i) (nonempty_range_iff.mpr hk.ne')
    have ez : Z p (k+k)=(1+z)*Z p k := by
      dsimp only [Z]; rw [sum_range_add]; simp_rw [pow_add]; rw [←mul_sum,add_mul,one_mul]
    have ea : A p a (k+k)=A p a k+z*(A p a k+h*Z p k) := by
      dsimp only [A,Z]; rw [sum_range_add]; congr 1; simp only [Finset.mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro i _; rw [pow_add,Nat.cast_add]; dsimp only [z,h]; ring
    have eb : B p a (k+k)=B p a k+z*(B p a k+2*h*A p a k+h^2*Z p k) := by
      dsimp only [A,B,Z]; rw [sum_range_add]; congr 1
      simp only [Finset.mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
      rw [pow_add,Nat.cast_add]; dsimp only [z,h]; ring
    change obs p a k=(h*z/(1+z),h^2*z/(1+z)^2)
    dsimp only [obs,M,V]
    rw [ez,ea,eb]
    simp only [Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  rw [form _ _ _ rp hn,form _ _ _ sp hm,Prod.mk.injEq]
  let h := g*(n:ℝ); let H := G*(m:ℝ); let z := r^n; let w := s^m
  have hp : 0<h := mul_pos gp (by exact_mod_cast hn)
  have HP : 0<H := mul_pos Gp (by exact_mod_cast hm)
  have zp : 0<z := pow_pos rp _; have wp : 0<w := pow_pos sp _
  let x := fun a t : ℝ => a*t/(1+t); let y := fun a t : ℝ => a^2*t/(1+t)^2
  change (x h z=x H w ∧ y h z=y H w) ↔ h=H ∧ z=w
  have restore a t (pa : 0<a) (pt : 0<t) : (x a t)^2/y a t=t ∧ x a t+y a t/x a t=a := by
    dsimp only [x,y]; constructor <;> field_simp; ring
  constructor
  · rintro ⟨e,f⟩; have j := restore h z hp zp; have k := restore H w HP wp; rw [e,f] at j
    exact ⟨j.2.symm.trans k.2,j.1.symm.trans k.1⟩
  · rintro ⟨e,f⟩; rw [e,f]; simp

end InformationTheory
