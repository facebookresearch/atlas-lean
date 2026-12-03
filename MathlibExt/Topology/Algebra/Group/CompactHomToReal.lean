/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# Continuous homomorphisms from a compact group to the real numbers

A continuous group homomorphism $f$ from a compact topological group $G$ to the additive group of
$\mathbb{R}$ is zero: its range is compact, hence bounded, while the multiples $n f(g)$ of a
nonzero value $f(g)$ are unbounded.

## Main results

* `AddMonoidHom.eq_zero_of_continuous_of_compactSpace`: a continuous homomorphism `G →+ ℝ` from
  a compact topological additive group is zero.
* `MonoidHom.eq_one_of_continuous_of_compactSpace`: the same for a compact topological group
  written multiplicatively, with the additive group of $\mathbb{R}$ as `Multiplicative ℝ`.

## References

* L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), Chapter II: the
  proof of Lemma 1.1.4, p. 43, where a multilinear map from a compact group to $\mathbb{R}$ is
  zero, and the proof of 2.1, p. 49, where an additive map from a compact group to a real vector
  space is zero.
-/

@[expose] public section

/-- **Bounded multiples.** If a real number $x$ has all its multiples $n x$, for $n \in
\mathbb{N}$, in a bounded set $s \subseteq \mathbb{R}$, then $x = 0$. -/
theorem Real.eq_zero_of_forall_nsmul_mem_of_isBounded {s : Set ℝ} (hs : Bornology.IsBounded s)
    {x : ℝ} (hx : ∀ n : ℕ, n • x ∈ s) : x = 0 := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  by_contra h
  have hpos : 0 < |x| := abs_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |x|)
  have hle := hC _ (hx n)
  rw [Real.norm_eq_abs, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hle
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- **Continuous homomorphisms from a compact group to the real numbers.** Let $G$ be a compact
topological group, written additively, and $f \colon G \to \mathbb{R}$ a continuous group
homomorphism to the additive group of $\mathbb{R}$. Then $f = 0$.

This is the fact used in the proofs of Lemma 1.1.4 (p. 43) and of 2.1 (p. 49) of Chapter II of
L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985). -/
theorem AddMonoidHom.eq_zero_of_continuous_of_compactSpace {G : Type*} [TopologicalSpace G]
    [AddGroup G] [IsTopologicalAddGroup G] [CompactSpace G] (f : G →+ ℝ) (hf : Continuous f) :
    f = 0 := by
  refine AddMonoidHom.ext fun g => ?_
  rw [AddMonoidHom.zero_apply]
  exact Real.eq_zero_of_forall_nsmul_mem_of_isBounded (isCompact_range hf).isBounded
    fun n => ⟨n • g, map_nsmul f n g⟩

/-- **Continuous homomorphisms from a compact group to the real numbers, multiplicative form.**
Let $G$ be a compact topological group and $f \colon G \to \mathbb{R}$ a continuous group
homomorphism to the additive group of $\mathbb{R}$, here `Multiplicative ℝ`. Then $f$ is trivial:
$f(g) = 0$ for every $g \in G$.

This is the fact used in the proofs of Lemma 1.1.4 (p. 43) and of 2.1 (p. 49) of Chapter II of
L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985). -/
theorem MonoidHom.eq_one_of_continuous_of_compactSpace {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] (f : G →* Multiplicative ℝ)
    (hf : Continuous f) : f = 1 := by
  refine MonoidHom.ext fun g => ?_
  have h : Multiplicative.toAdd (f g) = 0 :=
    Real.eq_zero_of_forall_nsmul_mem_of_isBounded
      (isCompact_range (continuous_toAdd.comp hf)).isBounded fun n =>
        ⟨g ^ n, by simp only [Function.comp_apply, map_pow, toAdd_pow]⟩
  rw [MonoidHom.one_apply, ← ofAdd_toAdd (f g), h, ofAdd_zero]

end
