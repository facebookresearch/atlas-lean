/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Homogeneous cochains of a discrete group

Let `X` be a topological representation of a topological group `G`. In degree `n`, Mathlib's
complex of homogeneous cochains `TopRep.homogeneousCochains X` consists of the `G`-invariant
elements of `C(G, C(G, …, C(G, X)))`, with `n + 1` copies of `G`. When `G` is discrete, these are
the functions `c : G^{n+1} → X` with `c (g t₀, …, g tₙ) = g • c (t₀, …, tₙ)`.

* `TopRep.toRep X`: the `k`-linear representation underlying `X`, forgetting the topologies.
* `TopRep.homogeneousCochainsLinearEquiv X n`: for discrete `G`, the homogeneous cochains of
  degree `n` are `k`-linearly equivalent to the functions `G^n → X`, the inhomogeneous cochains
  of `X.toRep`. A cochain `c` goes to `g ↦ c (1, g₀, g₀ g₁, …, g₀ ⋯ g_{n-1})`, and a function `f`
  to `t ↦ t₀ • f (t₀⁻¹ t₁, …, t_{n-1}⁻¹ tₙ)`.
-/

@[expose] public section

namespace TopRep

universe w u v

/-- The `k`-linear representation of `G` underlying a topological representation `X`, forgetting
the topologies of `k` and `X`. -/
abbrev toRep {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Monoid G]
    (X : TopRep.{w, u, v} k G) : Rep.{w, u, v} k G :=
  Rep.of X.ρ.toRepresentation

end TopRep

end

public section

namespace TopRep

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

-- The value of an element of `C(G, C(G, …, C(G, X)))`, with `m` copies of `G`, at a tuple of `m`
-- elements of `G`, the first coordinate being evaluated first.
private def evalAt (X : TopRep.{u, u, u} k G) : (m : ℕ) → resolutionX X m → (Fin m → G) → X
  | 0, a, _ => a
  | m + 1, f, t => evalAt X m (f (t 0)) (Fin.tail t)

-- Evaluation at all tuples is injective.
private theorem evalAt_injective (X : TopRep.{u, u, u} k G) :
    ∀ m : ℕ, Function.Injective (evalAt X m)
  | 0, f, g, h => congrFun h Fin.elim0
  | m + 1, f, g, h => by
      apply ContinuousMap.ext
      intro x
      apply evalAt_injective X m
      funext y
      exact congrFun h (Fin.cons x y)

private theorem evalAt_add (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (a b : resolutionX X m), evalAt X m (a + b) = evalAt X m a + evalAt X m b
  | 0, _, _ => rfl
  | m + 1, a, b => funext fun t => by
      change evalAt X m (a (t 0) + b (t 0)) (Fin.tail t) = _
      rw [evalAt_add]
      rfl

private theorem evalAt_smul (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (r : k) (a : resolutionX X m), evalAt X m (r • a) = r • evalAt X m a
  | 0, _, _ => rfl
  | m + 1, r, a => funext fun t => by
      change evalAt X m (r • a (t 0)) (Fin.tail t) = _
      rw [evalAt_smul]
      rfl

-- Evaluation turns the diagonal action into `(g • c) (t) = g • c (g⁻¹ t)`.
private theorem evalAt_action (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (g : G) (a : resolutionX X m) (t : Fin m → G),
      evalAt X m ((resolutionX X m).ρ g a) t = X.ρ g (evalAt X m a fun i => g⁻¹ * t i)
  | 0, _, _, _ => rfl
  | m + 1, g, a, t => by
      change evalAt X m ((resolutionX X m).ρ g (a (g⁻¹ * t 0))) (Fin.tail t) = _
      rw [evalAt_action]
      rfl

-- An invariant element `c` satisfies `c (g t) = g • c (t)`.
private theorem evalAt_mul_of_mem (X : TopRep.{u, u, u} k G) {m : ℕ} {c : resolutionX X m}
    (hc : c ∈ (resolutionX X m).ρ.invariants) (g : G) (t : Fin m → G) :
    evalAt X m c (fun i => g * t i) = X.ρ g (evalAt X m c t) := by
  have h := evalAt_action X m g c fun i => g * t i
  rw [(ContRepresentation.mem_invariants c).1 hc g] at h
  simpa only [inv_mul_cancel_left] using h

omit [TopologicalSpace G] [IsTopologicalGroup G] in
-- `t₀⁻¹ tᵢ` is the `i`-th partial product of the quotients `t_j⁻¹ t_{j+1}`.
private theorem partialProd_inv_mul {n : ℕ} (t : Fin (n + 1) → G) (i : Fin (n + 1)) :
    Fin.partialProd (fun j : Fin n => (t j.castSucc)⁻¹ * t j.succ) i = (t 0)⁻¹ * t i := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, inv_mul_cancel]
  | succ i ih => rw [Fin.partialProd_succ, ih, mul_assoc, mul_inv_cancel_left]

variable [DiscreteTopology G]

-- For discrete `G`, the element of `C(G, C(G, …, C(G, X)))` with given values at all tuples.
private def ofTuple (X : TopRep.{u, u, u} k G) : (m : ℕ) → ((Fin m → G) → X) → resolutionX X m
  | 0, f => f Fin.elim0
  | m + 1, f => (⟨fun x => ofTuple X m fun t => f (Fin.cons x t), continuous_of_discreteTopology⟩ :
      C(G, resolutionX X m))

private theorem evalAt_ofTuple (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (f : (Fin m → G) → X), evalAt X m (ofTuple X m f) = f
  | 0, f => funext fun t => congrArg f (Subsingleton.elim _ _)
  | m + 1, f => funext fun t => by
      change evalAt X m (ofTuple X m fun s => f (Fin.cons (t 0) s)) (Fin.tail t) = f t
      rw [evalAt_ofTuple, Fin.cons_self_tail]

/-- For a group `G` with the discrete topology and a topological representation `X`, the
homogeneous cochains of degree `n`, the `G`-invariant elements `c` of `C(G, C(G, …, C(G, X)))` with
`n + 1` copies of `G`, are `k`-linearly equivalent to the functions `G^n → X`. A cochain `c` goes to
`g ↦ c (1, g₀, g₀ g₁, …, g₀ ⋯ g_{n-1})`, and a function `f` to
`t ↦ t₀ • f (t₀⁻¹ t₁, …, t_{n-1}⁻¹ tₙ)`. -/
noncomputable def homogeneousCochainsLinearEquiv (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (homogeneousCochains X).X n ≃ₗ[k] ((Fin n → G) → X) where
  toFun c g := evalAt X (n + 1) c.1 (Fin.partialProd g)
  map_add' c c' := funext fun g => by
    change evalAt X (n + 1) (c.1 + c'.1) _ = _
    rw [evalAt_add]
    rfl
  map_smul' r c := funext fun g => by
    change evalAt X (n + 1) (r • c.1) _ = _
    rw [evalAt_smul]
    rfl
  invFun f := ⟨ofTuple X (n + 1) fun t => X.ρ (t 0) (f fun j => (t j.castSucc)⁻¹ * t j.succ), by
    rw [ContRepresentation.mem_invariants]
    intro g
    apply evalAt_injective X (n + 1)
    funext t
    rw [evalAt_action, evalAt_ofTuple]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      ContRepresentation.apply_apply]⟩
  left_inv c := by
    apply Subtype.ext
    apply evalAt_injective X (n + 1)
    funext t
    dsimp only
    rw [evalAt_ofTuple]
    rw [show Fin.partialProd (fun j : Fin n => (t j.castSucc)⁻¹ * t j.succ) =
        fun i => (t 0)⁻¹ * t i from funext (partialProd_inv_mul t), ← evalAt_mul_of_mem X c.2]
    simp only [mul_inv_cancel_left]
  right_inv f := funext fun g => by
    dsimp only
    rw [evalAt_ofTuple]
    simp only [Fin.partialProd_zero, Fin.partialProd_right_inv, map_one, one_apply_eq_self]

end TopRep

end
