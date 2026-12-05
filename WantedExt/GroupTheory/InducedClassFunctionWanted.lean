/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.ClassFunction
public import MathlibExt.RepresentationTheory.ClassFunctionInduced
public import Mathlib.GroupTheory.Coset.Defs

/-!
# Induced class functions by coset representatives

`ClassFunction.induced H φ` is the normalized Frobenius sum
`|H|⁻¹ * ∑ x : G, [x⁻¹ * g * x ∈ H] * φ (x⁻¹ * g * x)`, which depends only on the values of
`φ` on `H`. The wanted theorem `induced_eq_sum_rightCosetRep` states the sum over
representatives of the right cosets of `H` for any class function `ψ` on `H`, extended by zero
off `H`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InducedClassFunctionWanted

open MathlibExt.GroupTheory.ClassFunctionWanted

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
public theorem_wanted induced_eq_sum_rightCosetRep (G : Type*) [Group G] [Fintype G]
    (H : Subgroup G) (k : Type*) [Field k] [NeZero (Nat.card H : k)]
    (ψ : H → k) (hψ : IsClassFunction ψ)
    (s : Quotient (QuotientGroup.rightRel H) → G) (hs : ∀ σ, Quotient.mk _ (s σ) = σ)
    (g : G) :
    ClassFunction.induced H (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) g =
      ∑ σ : Quotient (QuotientGroup.rightRel H),
        if hσ : s σ * g * (s σ)⁻¹ ∈ H then ψ ⟨s σ * g * (s σ)⁻¹, hσ⟩ else 0

end MathlibExt.GroupTheory.InducedClassFunctionWanted
