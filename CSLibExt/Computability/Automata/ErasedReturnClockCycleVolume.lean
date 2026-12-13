/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Erasing a return clock in a unary orbit inventory -/

@[expose] public section
namespace ClockHole
open Finset

/-- **A clock panel sums the state masses in the returning cycle classes.**
Class $(i,j)$ consists of cycles of length $p^i q^j$ for distinct primes. With
cutoffs $u,v$, both exclusive, these and only these classes have returned when
the two prime exponents lie below the cutoffs. A zero cutoff gives an empty sum.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state transitions. The return panel is local. Defined here. -/
def panel (f : Nat → Nat → ℤ) (u v : Nat) := ∑ i ∈ range u,∑ j ∈ range v,f i j

private def step (s i : Nat) : ℤ := (if i=s then 1 else 0)-(if i=s+1 then 1 else 0)

private theorem sumstep s u : (∑ i ∈ range u,step s i)=if u=s+1 then 1 else 0 := by
  simp only [step,sum_sub_distrib,sum_ite_eq',mem_range]; split_ifs <;> omega

private theorem invert s t (f g : Nat → Nat → ℤ) :
    (∀ u v,u≠s+1 ∨ v≠t+1 → panel f u v=panel g u v) ↔
      ∃ d : ℤ,∀ i j,g i j=f i j+d*step s i*step t j := by
  have response d u v : panel (fun i j => f i j+d*step s i*step t j) u v=
      panel f u v+(if u=s+1 ∧ v=t+1 then d else 0) := by
    simp only [panel,sum_add_distrib,←mul_sum,sumstep,←sum_mul];
    split_ifs <;> simp_all
  constructor
  · intro keep; let d:=panel g (s+1) (t+1)-panel f (s+1) (t+1)
    let h := fun i j => f i j+d*step s i*step t j
    have all u v : panel g u v=panel h u v := by
      rw [response]; split_ifs with eq
      · obtain ⟨rfl,rfl⟩ := eq; dsimp [d]; ring
      · rw [add_zero]; exact (keep _ _ (by tauto)).symm
    refine ⟨d,?_⟩; intro i j
    have cell (w : Nat → Nat → ℤ) : panel w (i+1) (j+1)-panel w i (j+1)-
        panel w (i+1) j+panel w i j=w i j := by simp [panel,sum_range_succ]; ring
    change g i j=h i j; rw [←cell g,←cell h]; simp only [all]
  · rintro ⟨d,law⟩ u v good; have eq : g=fun i j => f i j+d*step s i*step t j := funext₂ law
    rw [eq,response]; split_ifs <;> first | tauto | simp

/-- **All failures of identifiability at the missing clock are one alternating trade.**
The same signed amount is added to two opposite cells and removed from the
other two; even an infinite ledger cannot hide any other discrepancy.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
transitions. The single-clock ambiguity is local. Proved here. -/
theorem trade (s t : Nat) (f g : Nat → Nat → ℤ) :
    (∀ u v,u≠s+1 ∨ v≠t+1 → panel f u v=panel g u v) ↔ ∃ d : ℤ,∀ i j,
      g i j=f i j+d*((if i=s then 1 else 0)-(if i=s+1 then 1 else 0))*
        ((if j=t then 1 else 0)-(if j=t+1 then 1 else 0)) := invert s t f g

/-- **One missing return clock has a sharp population price set by its far corner.**
With positive base cycle lengths $p,q$, a state mass must be nonnegative and divisible by its
cycle length. If two
inventories agree at every other clock, the entire discrepancy is one signed
four-cell trade. Its magnitude is a multiple of the largest of the four lengths.
A distinct pair supported on these four cells, each with population at most $B$,
exists exactly when $B$ is at least twice that largest length. Even allowing
additional occupied classes cannot reduce the required mass on the four cells.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
state transitions. The missing-clock population price is local. Proved here. -/
theorem threshold (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (s t : Nat) :
    let w := fun i j : Nat => p^i*q^j
    let W := w (s+1) (t+1)
    let valid := fun (f : Nat → Nat → ℤ) => ∀ i j,0≤f i j ∧ w i j ∣ f i j
    let square := fun (f : Nat → Nat → ℤ) => f s t+f (s+1) t+f s (t+1)+f (s+1) (t+1)
    let agree := fun f g => ∀ u v,u≠s+1 ∨ v≠t+1 → panel f u v=panel g u v
    (∀ f g,valid f → valid g → agree f g → f≠g → 2*W≤square f ∧ 2*W≤square g) ∧
      ∀ B : ℤ,2*W≤B ↔ ∃ f g,valid f ∧ valid g ∧ agree f g ∧ f≠g ∧ square f≤B ∧ square g≤B ∧
        ∀ i j,(i≠s ∧ i≠s+1) ∨ (j≠t ∧ j≠t+1) → f i j=0 ∧ g i j=0 := by
  intro w W valid square agree; have pos : 0<W := by dsimp [W,w]; positivity
  have bound f g (vf : valid f) (vg : valid g) (same : agree f g) (ne : f≠g) :
      2*W≤square f ∧ 2*W≤square g := by
    obtain ⟨d,all⟩ := (invert s t f g).1 same
    have nz : d≠0 := by intro eq; apply ne; funext i j; simpa [eq] using (all i j).symm
    have a:=all s t; have b:=all (s+1) t; have c:=all s (t+1); have e:=all (s+1) (t+1)
    simp only [step,ite_true,ite_false,Nat.ne_add_one,Nat.add_one_ne_self,sub_zero,zero_sub,
      mul_one,mul_neg,neg_neg] at a b c e
    have dvd : W ∣ d := by convert dvd_sub (vg (s+1) (t+1)).2 (vf (s+1) (t+1)).2 using 1; omega
    have size : W≤|d| := Int.le_of_dvd (abs_pos.mpr nz) (by
      rcases abs_choice d with e|e <;> rw [e] <;> simpa using dvd)
    have nonneg (h : Nat → Nat → ℤ) (v : valid h) :=
      And.intro (v s t).1 (And.intro (v (s+1) t).1 (And.intro (v s (t+1)).1 (v (s+1) (t+1)).1))
    have := nonneg f vf; have := nonneg g vg; dsimp [square]; rcases abs_choice d with c|c <;> omega
  refine ⟨bound,?_⟩; intro B; constructor
  · intro budget
    let f := fun i j : Nat => if i=s ∧ j=t ∨ i=s+1 ∧ j=t+1 then W else 0
    let g := fun i j : Nat => if i=s ∧ j=t+1 ∨ i=s+1 ∧ j=t then W else 0
    have divides i j (hi : i≤s+1) (hj : j≤t+1) : w i j ∣ W :=
      mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj)
    have vf : valid f := by
      intro i j; dsimp [f]; split_ifs with c
      · exact ⟨pos.le,divides i j (by omega) (by omega)⟩
      · simp
    have vg : valid g := by
      intro i j; dsimp [g]; split_ifs with c
      · exact ⟨pos.le,divides i j (by omega) (by omega)⟩
      · simp
    refine ⟨f,g,vf,vg,(invert s t f g).2 ⟨-W,?_⟩,?_,?_,?_,?_⟩
    · intro i j; dsimp [f,g,step]; split_ifs <;> omega
    · intro eq; have e := congrFun (congrFun eq s) t; simp [f,g] at e; omega
    · simpa [square,f,two_mul] using budget
    · simpa [square,g,two_mul] using budget
    · intro i j bad; simp [f,g,show ¬(i=s ∧ j=t ∨ i=s+1 ∧ j=t+1) by omega,
        show ¬(i=s ∧ j=t+1 ∨ i=s+1 ∧ j=t) by omega]
  · rintro ⟨f,g,v,u,a,n,b,_,_⟩; exact (bound f g v u a n).1.trans b

/-- **Combining cheap missing clocks cannot defeat the single-clock population threshold.**
Leave any finite family of interior return readings unobserved on a bounded
clock grid. If two cycle inventories differ at a reading but agree off this
family, some erased clock has twice its corner cycle length no greater than the
total population. Thus holes with individual thresholds above the census cannot
cooperate, even when their four-cell neighborhoods overlap. The single-hole
witness above attains each individual threshold using only its four cells.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The finite-family erasure test is local. Proved here. -/
theorem mask (p q : ℤ) (N M : Nat) (holes : Finset (Nat × Nat))
    (inside : ∀ z ∈ holes, z.1 < N ∧ z.2 < M) (f g : Nat → Nat → ℤ)
    (vf : ∀ i j, 0 ≤ f i j ∧ p ^ i * q ^ j ∣ f i j) (vg : ∀ i j, 0 ≤ g i j ∧ p ^ i * q ^ j ∣ g i j)
    (known : ∀ i j, (i, j) ∉ holes → panel f i j = panel g i j)
    (different : ∃ i j, panel f i j ≠ panel g i j) :
    ∃ z ∈ holes,2*(p^z.1*q^z.2)≤panel f N M := by
  let H := holes.filter (fun z => panel f z.1 z.2≠panel g z.1 z.2)
  obtain ⟨i,j,neq⟩ := different
  have mem : (i,j) ∈ H := mem_filter.mpr ⟨by_contra (fun h => neq (known i j h)),neq⟩
  obtain ⟨⟨u,v⟩,inH,top⟩ := exists_max_image H (fun z => z.1+z.2) ⟨_,mem⟩
  have hh := (mem_filter.mp inH).1; have gap := (mem_filter.mp inH).2
  have interior := inside _ hh; refine ⟨_,hh,?_⟩
  have bigger a b (bnd : u+v<a+b) : panel f a b=panel g a b := by
    by_contra no; have k : (a,b) ∈ H := mem_filter.mpr ⟨by_contra (fun h => no (known a b h)),no⟩
    have t : a+b≤u+v := top (a,b) k; omega
  let D := panel g u v-panel f u v
  have diff : D=g u v-f u v := by
    have cell w : panel w (u+1) (v+1)-panel w u (v+1)-panel w (u+1) v+panel w u v=w u v := by
      simp [panel,sum_range_succ]; ring
    dsimp [D]; rw [←cell f,←cell g,bigger (u+1) (v+1) (by omega),bigger u (v+1) (by omega),
      bigger (u+1) v (by omega)]; ring
  have nz : D≠0 := sub_ne_zero.mpr (Ne.symm gap)
  have dvd : p^u*q^v ∣ D := diff ▸ dvd_sub (vg u v).2 (vf u v).2
  have price : p^u*q^v≤|D| := Int.le_of_dvd (abs_pos.mpr nz) (by
    rcases abs_choice D with h|h <;> rw [h] <;> simpa using dvd)
  have q4 (w : Nat → Nat → ℤ) (pos : ∀ i j,0≤w i j) (r c : Nat) :
      0≤panel w u v ∧ panel w u v≤panel w (u+r) v ∧ panel w u v≤panel w u (v+c) ∧
        panel w (u+r) v+panel w u (v+c)≤panel w (u+r) (v+c)+panel w u v := by
    have a : 0≤∑ i ∈ range u,∑ j ∈ range v,w i j :=
      sum_nonneg (fun i _ => sum_nonneg (fun j _ => pos i j))
    have b : 0≤∑ i ∈ range r,∑ j ∈ range v,w (u+i) j :=
      sum_nonneg (fun i _ => sum_nonneg (fun j _ => pos _ _))
    have c' : 0≤∑ i ∈ range u,∑ j ∈ range c,w i (v+j) :=
      sum_nonneg (fun i _ => sum_nonneg (fun j _ => pos _ _))
    have d : 0≤∑ i ∈ range r,∑ j ∈ range c,w (u+i) (v+j) :=
      sum_nonneg (fun i _ => sum_nonneg (fun j _ => pos _ _))
    simp only [panel,sum_range_add,sum_add_distrib]; omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le interior.1.le
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le interior.2.le
  have far (w : Nat → Nat → ℤ) (pos : ∀ i j,0≤w i j) := q4 w pos r c
  have a:=far f (fun i j => (vf i j).1); have b:=far g (fun i j => (vg i j).1)
  rw [←hr,←hc] at a b
  have en k : (N,k) ∉ holes := fun h => (lt_irrefl N) (inside _ h).1
  have em k : (k,M) ∉ holes := fun h => (lt_irrefl M) (inside _ h).2
  rw [←known N v (en _),←known u M (em _),←known N M (em _)] at b
  dsimp only [D] at *; rcases abs_choice (panel g u v-panel f u v) with l|l <;> omega

end ClockHole
