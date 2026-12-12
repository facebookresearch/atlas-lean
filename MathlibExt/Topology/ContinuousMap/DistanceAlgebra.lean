/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Density from distance functions

Distance functions separate points. On a space with two distinct points, the sum of the two
corresponding distance functions is nowhere zero. This second fact allows us to remove the
constants introduced to apply the unital Stone–Weierstrass theorem.
-/

public section

open Set

namespace ContinuousMap

/-- **Distance to a fixed point as a continuous function.**
For a point $p$ of a metric space $(X,d)$, the associated distance function sends $x \in X$ to
$d(p,x)$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.11, p. 190. Lebl specifies this distance function on a compact metric space with at
least two points; bundling it without those restrictions is derived here. -/
@[expose] noncomputable def distanceFrom {X : Type*} [MetricSpace X] (p : X) : C(X, ℝ) :=
  ⟨dist p, continuous_const.dist continuous_id⟩

private theorem mul_adjoin_mem {X : Type*} [TopologicalSpace X]
    (B : NonUnitalSubalgebra ℝ C(X, ℝ)) {u v : C(X, ℝ)} (hu : u ∈ B)
    (hv : v ∈ Algebra.adjoin ℝ (B : Set C(X, ℝ))) : u * v ∈ B := by
  change v ∈ (Algebra.adjoin ℝ (B : Set C(X, ℝ))).toSubmodule at hv
  rw [Algebra.adjoin_nonUnitalSubalgebra_eq_span, Submodule.mem_sup] at hv
  obtain ⟨w, hw, t, ht, rfl⟩ := hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [mul_add, mul_smul_comm, mul_one]
  exact B.add_mem (B.toSubmodule.smul_mem _ hu) (B.mul_mem hu ht)

/-- **Distance functions in the closure force density of a real algebra.**
Let $(X,d)$ be a compact metric space with at least two points. Let $A$ be a real linear subspace
of $C(X,\mathbb R)$ closed under multiplication. If the uniform closure of $A$ contains
$x\mapsto d(p,x)$ for every $p\in X$, then this closure is all of $C(X,\mathbb R)$.
The hypothesis does not require $A$ to contain the constant function one.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.11, p. 190. -/
theorem dense_of_distanceFrom_mem_closure {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nontrivial X] (A : NonUnitalSubalgebra ℝ C(X, ℝ))
    (hd : ∀ p : X, distanceFrom p ∈ closure (A : Set C(X, ℝ))) : Dense (A : Set C(X, ℝ)) := by
  let B := A.topologicalClosure
  let U := Algebra.adjoin ℝ (B : Set C(X, ℝ))
  have hm (p : X) : distanceFrom p ∈ B := hd p
  have hsep : U.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨distanceFrom x, Algebra.subset_adjoin (hm x), rfl⟩, ?_⟩
    simpa [distanceFrom] using (dist_pos.mpr hxy).ne'
  have hU : closure (U : Set C(X, ℝ)) = univ := by
    change (U.topologicalClosure : Set C(X, ℝ)) = univ
    rw [subalgebra_topologicalClosure_eq_top_of_separatesPoints U hsep]
    rfl
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  let u := distanceFrom p + distanceFrom q
  have hu : u ∈ B := B.add_mem (hm p) (hm q)
  have hpos (x : X) : 0 < u x := by
    change 0 < dist p x + dist q x
    have ht := dist_triangle p x q
    rw [dist_comm x q] at ht
    exact (dist_pos.mpr hpq).trans_le ht
  have hmul : MapsTo (fun v : C(X, ℝ) => u * v) (U : Set C(X, ℝ)) (B : Set C(X, ℝ)) :=
    fun _ hv => mul_adjoin_mem B hu hv
  have hcl := hmul.closure (continuous_const.mul continuous_id)
  rw [hU, A.isClosed_topologicalClosure.closure_eq] at hcl
  intro f
  let v : C(X, ℝ) := ⟨fun x => f x / u x, f.continuous.div u.continuous (fun x => (hpos x).ne')⟩
  have he : u * v = f := by
    ext x
    change u x * (f x / u x) = f x
    field_simp [(hpos x).ne']
  exact he ▸ hcl (mem_univ v)

/-- **On a singleton the zero algebra contains every distance function but is not dense.**
If $(X,d)$ is a one-point metric space, the zero real algebra in $C(X,\mathbb R)$ contains the
function $x\mapsto d(p,x)$ for each $p\in X$, but the constant function one does not belong to
its uniform closure.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.11 (posed as an exercise), p. 190, requires at least two points; the singleton
example is derived here. -/
theorem singleton_distance_algebra_obstruction {X : Type*} [MetricSpace X] [Unique X] :
    (∀ p : X, distanceFrom p ∈ (⊥ : NonUnitalSubalgebra ℝ C(X, ℝ))) ∧
      (1 : C(X, ℝ)) ∉ closure ((⊥ : NonUnitalSubalgebra ℝ C(X, ℝ)) : Set C(X, ℝ)) := by
  constructor
  · intro p
    have he : distanceFrom p = 0 := by
      ext x
      change dist p x = 0
      exact dist_eq_zero.mpr (Subsingleton.elim _ _)
    rw [he]
    exact zero_mem _
  · have he : ((⊥ : NonUnitalSubalgebra ℝ C(X, ℝ)) : Set C(X, ℝ)) = {0} := by
      ext f
      simp
    rw [he, closure_singleton]
    exact one_ne_zero

end ContinuousMap
