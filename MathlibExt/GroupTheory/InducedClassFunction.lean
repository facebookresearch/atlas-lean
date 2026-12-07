/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ClassFunction
public import MathlibExt.RepresentationTheory.ClassFunctionInduced
public import Mathlib.GroupTheory.Coset.Defs

/-!
# Induced class functions by coset representatives

For a finite group `G`, a subgroup `H`, and a field `k` in which `Nat.card H` is nonzero,
`induced_eq_sum_rightCosetRep` expresses the induction of a class function on `H`, extended
by zero, as a sum over any representatives of the right cosets of `H`. The proof reindexes
by inversion, sums over right-coset fibers, uses invariance under conjugation by `H`, and
cancels the subgroup order.

Sources: P. Etingof et al., Introduction to representation theory, January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the Remark after it, p. 55, for
characters; V. Serganova, Representation theory lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition of
$\mathrm{Ind}_H^G$ on class functions after Theorem 2.4, for class functions, with
representatives `r` of the left cosets `r H` (so `r⁻¹` represents the right coset `H r⁻¹`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InducedClassFunctionWanted

open MathlibExt.GroupTheory.ClassFunctionWanted

private def rightFiberEquiv (G : Type*) [Group G] (H : Subgroup G)
    (s : Quotient (QuotientGroup.rightRel H) → G)
    (hs : ∀ σ, Quotient.mk _ (s σ) = σ) (σ : Quotient (QuotientGroup.rightRel H)) :
    {x : G // Quotient.mk (QuotientGroup.rightRel H) x = σ} ≃ H :=
  (Equiv.subtypeEquivRight fun x => by
    have hq : Quotient.mk (QuotientGroup.rightRel H) x = σ ↔
        Quotient.mk (QuotientGroup.rightRel H) x = Quotient.mk _ (s σ) := by rw [hs σ]
    rw [hq, Quotient.eq, QuotientGroup.rightRel_apply, mem_rightCoset_iff]
    simpa only [SetLike.mem_coe, mul_inv_rev, inv_inv] using
      (H.inv_mem_iff (x := s σ * x⁻¹)).symm).trans
    (Subgroup.rightCosetEquivSubgroup (s σ))

open scoped Classical in
private theorem ext_conj (G : Type*) [Group G] (H : Subgroup G) (k : Type*) [Zero k]
    (ψ : H → k) (hψ : IsClassFunction ψ) (a : H) (x : G) :
    (if hx : (a : G) * x * (a : G)⁻¹ ∈ H then ψ ⟨(a : G) * x * (a : G)⁻¹, hx⟩ else 0) =
      (if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) := by
  have hmem : (a : G) * x * (a : G)⁻¹ ∈ H ↔ x ∈ H := by
    constructor
    · intro hx
      have h := H.mul_mem (H.mul_mem (H.inv_mem a.property) hx) a.property
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
    · intro hx
      exact H.mul_mem (H.mul_mem a.property hx) (H.inv_mem a.property)
  by_cases hx : x ∈ H
  · simp only [hx, hmem.mpr hx, dite_true]
    exact hψ ⟨x, hx⟩ a
  · simp only [hx, hmem.not.mpr hx, dite_false]

open scoped Classical in
/-- **Induced class function by right coset representatives.** Let $G$ be a finite group, $H$ a
subgroup, $k$ a field in which the order of $H$ is invertible, and $\psi : H \to k$ a class
function on $H$. Extend $\psi$ by zero to $\varphi : G \to k$. For every choice of
representatives $s_\sigma \in \sigma$ of the right cosets $\sigma = Hx$ of $H$ in $G$ and every
$g \in G$, the induced class function, the normalized sum
$\mathrm{Ind}_H^G \varphi(g) = |H|^{-1} \sum_{x \in G} \varphi(x^{-1} g x)$, takes at $g$ the
value $\sum_\sigma \psi(s_\sigma g s_\sigma^{-1})$, the sum over the cosets $\sigma$ with
$s_\sigma g s_\sigma^{-1} \in H$.

Sources: P. Etingof et al., Introduction to representation theory, January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the Remark after it, p. 55, for
characters; V. Serganova, Representation theory lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition of
$\mathrm{Ind}_H^G$ on class functions after Theorem 2.4, for class functions, with
representatives `r` of the left cosets `r H` (so `r⁻¹` represents the right coset `H r⁻¹`). -/
public theorem induced_eq_sum_rightCosetRep (G : Type*) [Group G] [Fintype G]
    (H : Subgroup G) (k : Type*) [Field k] [NeZero (Nat.card H : k)]
    (ψ : H → k) (hψ : IsClassFunction ψ)
    (s : Quotient (QuotientGroup.rightRel H) → G) (hs : ∀ σ, Quotient.mk _ (s σ) = σ)
    (g : G) :
    ClassFunction.induced H (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) g =
      ∑ σ : Quotient (QuotientGroup.rightRel H),
        if hσ : s σ * g * (s σ)⁻¹ ∈ H then ψ ⟨s σ * g * (s σ)⁻¹, hσ⟩ else 0 := by
  let φ : G → k := fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0
  calc
    ClassFunction.induced H φ g = (Nat.card H : k)⁻¹ * ∑ x : G, φ (x⁻¹ * g * x) := by
      rw [ClassFunction.induced_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x⁻¹ * g * x ∈ H <;> simp [φ, hx]
    _ = (Nat.card H : k)⁻¹ * ∑ x : G, φ (x * g * x⁻¹) := by
      congr 1
      exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp
    _ = (Nat.card H : k)⁻¹ * ∑ σ : Quotient (QuotientGroup.rightRel H),
        ∑ x : {x : G // Quotient.mk (QuotientGroup.rightRel H) x = σ},
          φ ((x : G) * g * (x : G)⁻¹) := by
      congr 1
      exact (Fintype.sum_fiberwise (fun x : G => Quotient.mk (QuotientGroup.rightRel H) x)
        (fun x => φ (x * g * x⁻¹))).symm
    _ = (Nat.card H : k)⁻¹ * ∑ σ : Quotient (QuotientGroup.rightRel H),
        ∑ _a : H, φ (s σ * g * (s σ)⁻¹) := by
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      symm
      refine Fintype.sum_equiv (rightFiberEquiv G H s hs σ).symm _ _ fun a => ?_
      change φ (s σ * g * (s σ)⁻¹) = φ (((a : G) * s σ) * g * ((a : G) * s σ)⁻¹)
      simpa only [φ, mul_inv_rev, mul_assoc] using
        (ext_conj G H k ψ hψ a (s σ * g * (s σ)⁻¹)).symm
    _ = ∑ σ : Quotient (QuotientGroup.rightRel H), φ (s σ * g * (s σ)⁻¹) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
      rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (NeZero.ne _), one_mul]

end MathlibExt.GroupTheory.InducedClassFunctionWanted
