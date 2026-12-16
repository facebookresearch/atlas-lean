/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Stone–Weierstrass without a unitality hypothesis

Adjoin one isolated point to the domain. Adding constants to functions extended by zero gives a
unital algebra on the enlarged space; having no common zero is exactly what is needed to separate
the new point from the old points. Subtracting the value at that point recovers the original
algebra. This gives the nonunital form from Lebl, *Basic Analysis II*, v6.3, §11.7.
-/

public section

open Set ContinuousMap

namespace ContinuousMap

variable {X K : Type*} [TopologicalSpace X] [RCLike K]

private def extendByZero (f : C(X, K)) : C(X ⊕ Unit, K) :=
  ⟨Sum.elim f (fun _ => 0), f.continuous.sumElim continuous_const⟩

private def centered (g : C(X ⊕ Unit, K)) : C(X, K) :=
  g.comp ⟨Sum.inl, continuous_inl⟩ - const X (g (.inr ()))

private theorem centered_apply (g : C(X ⊕ Unit, K)) (x : X) :
    centered g x = g (.inl x) - g (.inr ()) := rfl

private theorem centered_extendByZero (g : C(X, K)) : centered (extendByZero g) = g := by
  ext x
  change g x - 0 = g x
  exact sub_zero _

private def augmented (A : NonUnitalStarSubalgebra K C(X, K)) :
    StarSubalgebra K C(X ⊕ Unit, K) where
  carrier := {g | centered g ∈ A}
  zero_mem' := by simp [centered]
  one_mem' := by simp [centered]
  add_mem' := by
    intro f g hf hg
    have h : centered (f + g) = centered f + centered g := by
      ext x
      simp only [centered_apply, add_apply]
      abel
    change centered (f + g) ∈ A
    rw [h]
    exact A.add_mem hf hg
  mul_mem' := by
    intro f g hf hg
    have h : centered (f * g) = centered f * centered g + f (.inr ()) • centered g +
        g (.inr ()) • centered f := by
      ext x
      simp only [centered_apply, mul_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    change centered (f * g) ∈ A
    rw [h]
    exact A.add_mem (A.add_mem (A.mul_mem hf hg) (A.toSubmodule.smul_mem _ hg))
      (A.toSubmodule.smul_mem _ hf)
  algebraMap_mem' k := by
    have h : centered (algebraMap K C(X ⊕ Unit, K) k) = 0 := by ext; simp [centered_apply]
    change centered (algebraMap K C(X ⊕ Unit, K) k) ∈ A
    rw [h]
    exact A.zero_mem
  star_mem' := by
    intro f hf
    have h : centered (star f) = star (centered f) := by ext; simp [centered_apply]
    change centered (star f) ∈ A
    rw [h]
    exact star_mem hf

private theorem augmented_separates (A : NonUnitalStarSubalgebra K C(X, K))
    (hs : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y) (hn : ∀ x : X, ∃ f ∈ A, f x ≠ 0) :
    (augmented A).SeparatesPoints := by
  have mem {f : C(X, K)} (hf : f ∈ A) : extendByZero f ∈ augmented A := by
    change centered (extendByZero f) ∈ A
    rwa [centered_extendByZero]
  rintro (x | ⟨⟩) (y | ⟨⟩) hxy
  · obtain ⟨f, hf, hne⟩ := hs x y (fun e => hxy (e ▸ rfl))
    exact ⟨_, ⟨_, mem hf, rfl⟩, hne⟩
  · obtain ⟨f, hf, hne⟩ := hn x
    exact ⟨_, ⟨_, mem hf, rfl⟩, hne⟩
  · obtain ⟨f, hf, hne⟩ := hn y
    exact ⟨_, ⟨_, mem hf, rfl⟩, hne.symm⟩
  · exact (hxy rfl).elim

/-- **Stone–Weierstrass for a self-adjoint algebra without constants.** Let $X$ be a compact
topological space and $K$ a real- or complex-like normed field, such as $\mathbb R$ or
$\mathbb C$. Let $A$ be a $K$-linear subspace of
$C(X,K)$ closed under pointwise multiplication and conjugation. Suppose distinct points of $X$
are distinguished by some member of $A$, and for each $x\in X$ some $f\in A$ satisfies
$f(x)\ne 0$. Then $A$ is dense in $C(X,K)$ for uniform convergence. No constant functions are
required to belong to $A$ apart from zero.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Theorems 11.7.12 (p. 185) and 11.7.16 (p. 188), for compact metric spaces; the compact
topological-space version is derived here. -/
theorem dense_nonUnitalStarSubalgebra_of_separates [CompactSpace X]
    (A : NonUnitalStarSubalgebra K C(X, K)) (hs : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hn : ∀ x : X, ∃ f ∈ A, f x ≠ 0) : Dense (A : Set C(X, K)) := by
  have htop := starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (augmented A)
    (augmented_separates A hs hn)
  have hcl : closure (augmented A : Set C(X ⊕ Unit, K)) = univ := by
    change ((augmented A).topologicalClosure : Set C(X ⊕ Unit, K)) = univ
    rw [htop, StarSubalgebra.coe_top]
  have hc : Continuous (centered (X := X) (K := K)) :=
    (continuous_precomp _).sub (continuous_const'.comp (continuous_eval_const _))
  have hm : MapsTo centered (augmented A : Set C(X ⊕ Unit, K)) (A : Set C(X, K)) := fun _ h => h
  intro f
  rw [← centered_extendByZero f]
  apply hm.closure hc
  simp [hcl]

/-- **Stone–Weierstrass for a real algebra without constants.** Let $X$ be a compact topological
space. A real linear subspace $A$ of $C(X,\mathbb R)$ closed under pointwise multiplication is
dense for uniform convergence if it separates distinct points and, for every $x\in X$, some
member of $A$ is nonzero at $x$. It need not contain the constant function $1$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Theorem 11.7.12, p. 185, for compact metric spaces; the compact topological-space version is
derived here. -/
theorem dense_nonUnitalSubalgebra_real_of_separates [CompactSpace X]
    (A : NonUnitalSubalgebra ℝ C(X, ℝ)) (hs : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hn : ∀ x : X, ∃ f ∈ A, f x ≠ 0) : Dense (A : Set C(X, ℝ)) := by
  let B : NonUnitalStarSubalgebra ℝ C(X, ℝ) :=
    { A with star_mem' := fun {f} hf => by simpa only [star_trivial] using hf }
  exact dense_nonUnitalStarSubalgebra_of_separates B hs hn

/-- **Common zeros obstruct density.** Suppose every function in a family $A\subseteq C(X,K)$
vanishes at one point $x$ of a topological space $X$, where $K$ is a real- or complex-like normed
field. Then $A$ is not dense in the compact-open topology on $C(X,K)$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Example 11.7.10, p. 184, uses the common zero at $0$ of real polynomials with zero constant
coefficient on $[0,1]$; the statement for any family is derived here. -/
theorem not_dense_of_common_zero (A : Set C(X, K)) (x : X) (h : ∀ f ∈ A, f x = 0) :
    ¬ Dense A := by
  intro hd
  have hcl : closure A ⊆ {f : C(X, K) | f x = 0} :=
    closure_minimal (fun f hf => h f hf) (isClosed_eq (continuous_eval_const x) continuous_const)
  exact one_ne_zero (hcl (hd (1 : C(X, K))))

end ContinuousMap
