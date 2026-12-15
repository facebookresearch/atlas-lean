/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The implicit function theorem on open product neighbourhoods

Shrink the neighbourhood on which the zero set is a graph until the second partial derivative
is invertible throughout. At any point of that graph, uniqueness identifies the chosen function
with the local implicit function based there.
-/

public section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace EuclideanImplicitFunction

local notation "Coord[" n "]" => (Fin (n + 1) → ℝ)

/-- **Implicit function theorem on open product neighbourhoods.** Let $n,m,k\ge1$ be integers,
let $U\subseteq\mathbb R^n\times\mathbb R^m$ be open, and suppose $F:U\to\mathbb R^m$ is
$C^k$. Write $D_xF,D_yF$ for its partial derivatives in the two factors. Suppose $(a,b)\in U$,
$F(a,b)=0$, and $D_yF(a,b)$ is invertible. There are open neighbourhoods $A$ of $a$ and $B$ of
$b$, with $A\times B\subseteq U$, and a $C^k$ function $g:A\to B$ with $g(a)=b$. For each
$(x,y)\in A\times B$, $F(x,y)=0$ if and only if $y=g(x)$, so the function on $A$ is unique.
At every $x\in A$, $D_yF(x,g(x))$ is invertible and
$Dg(x)=-D_yF(x,g(x))^{-1}D_xF(x,g(x))$. Values of $F$ off $U$ and of $g$ off $A$ are not
prescribed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.5,
Theorem 8.5.6, p. 55. Lebl states the $C^1$ theorem with the derivative formula at the base
point; the finite $C^k$ statement and the formula throughout the graph are derived here. -/
theorem exists_unique_implicit_graph {n m k : ℕ} {U : Set (Coord[n] × Coord[m])}
    {F : Coord[n] × Coord[m] → Coord[m]} {a : Coord[n]} {b : Coord[m]} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ) F U) (hp : (a, b) ∈ U) (hzero : F (a, b) = 0)
    (hi : (fderiv ℝ F (a, b) ∘L inr ℝ (Coord[n]) (Coord[m])).IsInvertible) :
    ∃ (A : Set (Coord[n])) (B : Set (Coord[m])) (g : Coord[n] → Coord[m]),
      IsOpen A ∧ a ∈ A ∧ IsOpen B ∧ b ∈ B ∧ A ×ˢ B ⊆ U ∧ MapsTo g A B ∧
      g a = b ∧ ContDiffOn ℝ (k + 1 : ℕ) g A ∧
      (∀ x ∈ A, ∀ y ∈ B, F (x, y) = 0 ↔ y = g x) ∧
      ∀ x ∈ A, (fderiv ℝ F (x, g x) ∘L inr ℝ (Coord[n]) (Coord[m])).IsInvertible ∧
        HasFDerivAt g (-(fderiv ℝ F (x, g x) ∘L inr ℝ (Coord[n]) (Coord[m])).inverse ∘L
          (fderiv ℝ F (x, g x) ∘L inl ℝ (Coord[n]) (Coord[m]))) x := by
  let D (p : Coord[n] × Coord[m]) := fderiv ℝ F p ∘L inr ℝ (Coord[n]) (Coord[m])
  have hn : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have h₀ := (hF _ hp).contDiffAt (hU.mem_nhds hp)
  let g := h₀.implicitFunction hn hi
  have hgb : g a = b := h₀.implicitFunction_apply_self hn hi
  have hgc : ContDiffAt ℝ (k + 1 : ℕ) g a := h₀.contDiffAt_implicitFunction hn hi
  have hopenD : ContinuousAt D (a, b) := (h₀.continuousAt_fderiv hn).clm_comp continuousAt_const
  have hev : ∀ᶠ p in 𝓝 (a, b), p ∈ U ∧ (D p).IsInvertible ∧ (F p = 0 ↔ g p.1 = p.2) := by
    filter_upwards [hU.mem_nhds hp, hopenD.tendsto.eventually hi.eventually_nhds,
      h₀.eventually_apply_eq_iff_implicitFunction hn hi] with p hpU hpI hpG
    exact ⟨hpU, hpI, hzero ▸ hpG⟩
  obtain ⟨A₀, B, hoA₀, ha₀, hoB, hb, hrect⟩ := mem_nhds_prod_iff'.mp hev
  have hmap : ∀ᶠ x in 𝓝 a, g x ∈ B :=
    hgc.continuousAt.tendsto (hoB.mem_nhds (by rwa [hgb]))
  have hevA : ∀ᶠ x in 𝓝 a, (x ∈ A₀ ∧ g x ∈ B) ∧ ContDiffAt ℝ (k + 1 : ℕ) g x := by
    filter_upwards [hoA₀.mem_nhds ha₀, hmap, hgc.eventually (by simp)] with x hx hy hC
    exact ⟨⟨hx, hy⟩, hC⟩
  obtain ⟨A, hprop, hoA, ha⟩ := eventually_nhds_iff.mp hevA
  have hsub {x y} (hx : x ∈ A) (hy : y ∈ B) := hrect (show (x, y) ∈ A₀ ×ˢ B from
    ⟨(hprop x hx).1.1, hy⟩)
  refine ⟨A, B, g, hoA, ha, hoB, hb, fun z hz => (hsub hz.1 hz.2).1,
    fun x hx => (hprop x hx).1.2, hgb, fun x hx => (hprop x hx).2.contDiffWithinAt,
    fun x hx y hy => (hsub hx hy).2.2.trans eq_comm, ?_⟩
  intro x hx
  have hz := hsub hx (hprop x hx).1.2
  refine ⟨hz.2.1, ?_⟩
  have h₁ := (hF _ hz.1).contDiffAt (hU.mem_nhds hz.1)
  let g₁ := h₁.implicitFunction hn hz.2.1
  have hg₁ : g₁ x = g x := h₁.implicitFunction_apply_self hn hz.2.1
  have hcont : ContinuousAt g₁ x := (h₁.contDiffAt_implicitFunction hn hz.2.1).continuousAt
  have hB' : ∀ᶠ t in 𝓝 x, g₁ t ∈ B :=
    hcont.tendsto (hoB.mem_nhds (by rw [hg₁]; exact (hprop x hx).1.2))
  apply (h₁.hasStrictFDerivAt_implicitFunction hn hz.2.1).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [hoA.mem_nhds hx, hB', h₁.eventually_apply_implicitFunction hn hz.2.1]
    with t ht hBt heq
  exact (hsub ht hBt).2.2.mp (heq.trans (hz.2.2.mpr rfl))

end EuclideanImplicitFunction
