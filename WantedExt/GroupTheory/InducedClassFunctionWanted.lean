/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.ClassFunction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace MathlibExt.GroupTheory.InducedClassFunctionWanted

/-- **Coset sum for a choice of representatives.** Let $G$ be a finite group, $H$ a subgroup
and $\psi : H \to k$ a function. Given a choice `s` of representatives of the right cosets of
$H$ in $G$ and $g \in G$, this is the sum of $\psi(x_\sigma g x_\sigma^{-1})$ over the right
cosets $\sigma$ for which $x_\sigma g x_\sigma^{-1}$ lies in $H$. -/
noncomputable def sectionSum (G : Type*) [Group G] [Fintype G] (H : Subgroup G)
    (k : Type*) [Field k] (ψ : H → k)
    (s : Quotient (QuotientGroup.rightRel H) → G) (g : G) : k :=
  haveI : Fintype {σ : Quotient (QuotientGroup.rightRel H) //
      s σ * g * (s σ)⁻¹ ∈ H} := Fintype.ofFinite _
  ∑ σ : {σ : Quotient (QuotientGroup.rightRel H) // s σ * g * (s σ)⁻¹ ∈ H},
    ψ ⟨s σ * g * (s σ)⁻¹, σ.property⟩

/-- **Full-group sum.** Let $G$ be a finite group, $H$ a subgroup and $\psi : H \to k$ a
function. Given $g \in G$, this is the sum of $\psi(x g x^{-1})$ over all $x \in G$ for which
$x g x^{-1}$ lies in $H$. -/
noncomputable def fullGroupSum (G : Type*) [Group G] [Fintype G] (H : Subgroup G)
    (k : Type*) [Field k] (ψ : H → k) (g : G) : k :=
  haveI : Fintype {x : G // (x : G) * g * (x : G)⁻¹ ∈ H} := Fintype.ofFinite _
  ∑ x : {x : G // (x : G) * g * (x : G)⁻¹ ∈ H},
    ψ ⟨(x : G) * g * (x : G)⁻¹, x.property⟩

/-- **Induced class function.** Let $G$ be a finite group, $H$ a subgroup, $k$ an algebraically
closed field of characteristic $0$, and $\psi : H \to k$ a class function on $H$. Then there is
a class function $\mathrm{Ind}_H^G\psi : G \to k$ on $G$ which, for every choice of
representatives $x_\sigma$ of the right cosets $\sigma = Hx_\sigma$ of $H$ in $G$, takes at
$g \in G$ the value $\sum_{\sigma} \psi(x_\sigma g x_\sigma^{-1})$ over the cosets with
$x_\sigma g x_\sigma^{-1} \in H$ (hence is independent of the representatives), and which
satisfies the averaged formula $(\mathrm{Ind}_H^G\psi)(g) =
\frac{1}{|H|}\sum_{x \in G} \psi(x g x^{-1})$ over the $x \in G$ with $xgx^{-1} \in H$. The
algebraically closed hypothesis is the page's standing assumption; the averaged formula uses
that $|H| \ne 0$ in $k$.

Sources: P. Etingof et al., Introduction to representation theory, January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the Remark after it, p. 55;
V. Serganova, Representation theory lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition of
$\mathrm{Ind}_H^G$ on class functions after Theorem 2.4, under the standing assumption of
week 2, https://math.berkeley.edu/~serganov/math252/notes2.pdf, p. 2. -/
public theorem_wanted induced_class_function (G : Type*) [Group G] [Fintype G]
    (H : Subgroup G) (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (ψ : H → k) (hψ : ClassFunctionWanted.IsClassFunction ψ) :
    ∃ Ind : G → k, ClassFunctionWanted.IsClassFunction Ind ∧
      (∀ s : Quotient (QuotientGroup.rightRel H) → G,
        (∀ σ, Quotient.mk _ (s σ) = σ) →
        ∀ g : G, Ind g = sectionSum G H k ψ s g) ∧
      ∀ g : G, Ind g = (Nat.card ↥H : k)⁻¹ * fullGroupSum G H k ψ g

end MathlibExt.GroupTheory.InducedClassFunctionWanted
