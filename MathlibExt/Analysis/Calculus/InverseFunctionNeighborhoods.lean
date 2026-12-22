/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# An inverse on a pair of open neighbourhoods

Both the regularity and the derivative formula concern the same inverse throughout its domain.
-/

public section

open Set ContinuousLinearMap Filter
open scoped Topology ContDiff

namespace EuclideanInverseFunction

/-- **Inverse function theorem on an open image.** Let $d,k\ge1$ be integers and let $f$ be a
$C^k$ map from an open subset $U$ of $\mathbb R^d$ into $\mathbb R^d$. Suppose $a\in U$ and
$Df(a)$ is invertible. There are open neighbourhoods $V\subseteq U$ of $a$ and $W$ of $f(a)$
such that $f:V\to W$ is bijective. Its inverse $g:W\to V$ is $C^k$ on $W$, and for every
$x\in V$ the derivative $Df(x)$ is invertible and $Dg(f(x))=Df(x)^{-1}$. Extensions of these
functions outside their indicated domains need satisfy no conditions there.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Theorem 8.5.1,
pp. 51–54. The source gives the $C^1$ inverse and its derivative throughout the image. The finite
$C^k$ assertion is derived here. -/
theorem exists_open_inverse_of_fderiv_invertible {d k : ℕ} {U : Set (Fin (d + 1) → ℝ)}
    {a : Fin (d + 1) → ℝ} {f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ (k + 1 : ℕ) f U)
    (hi : (fderiv ℝ f a).IsInvertible) :
    ∃ (V W : Set (Fin (d + 1) → ℝ)) (g : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ f a ∈ W ∧ BijOn f V W ∧ MapsTo g W V ∧
      LeftInvOn g f V ∧ RightInvOn g f W ∧ ContDiffOn ℝ (k + 1 : ℕ) g W ∧
      ∀ x ∈ V, (fderiv ℝ f x).IsInvertible ∧ HasFDerivAt g (fderiv ℝ f x).inverse (f x) := by
  have hk : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have hc := (hf a ha).contDiffAt (hU.mem_nhds ha)
  obtain ⟨N, hN, hoN, haN⟩ := eventually_nhds_iff.mp
    ((hc.continuousAt_fderiv hk).tendsto.eventually hi.eventually_nhds)
  obtain ⟨e, he⟩ := hi
  have hd : HasFDerivAt f (e : _ →L[ℝ] _) a := he ▸ (hc.differentiableAt hk).hasFDerivAt
  let p := hc.toOpenPartialHomeomorph f hd hk
  let q := p.restrOpen (U ∩ N) (hU.inter hoN)
  have hq : (q : _ → _) = f := by simp [q, p]
  have hqa : a ∈ q.source := ⟨hc.mem_toOpenPartialHomeomorph_source hd hk, ha, haN⟩
  have hV : q.source ⊆ U := fun x hx => hx.2.1
  have hI : ∀ x ∈ q.source, (fderiv ℝ f x).IsInvertible := fun x hx => hN x hx.2.2
  have h_at {y} (hy : y ∈ q.target) := (hf _ (hV (q.map_target hy))).contDiffAt
    (hU.mem_nhds (hV (q.map_target hy)))
  refine ⟨q.source, q.target, q.symm, q.open_source, hqa, hV, q.open_target,
    hq ▸ q.map_source hqa, hq ▸ q.bijOn, q.mapsTo_symm, hq ▸ q.leftInvOn, hq ▸ q.rightInvOn,
    ?_, ?_⟩
  · intro y hy
    obtain ⟨e', he'⟩ := hI _ (q.map_target hy)
    have hd' : HasFDerivAt q (e' : _ →L[ℝ] _) (q.symm y) := by
      rw [hq, he']; exact ((h_at hy).differentiableAt hk).hasFDerivAt
    exact (q.contDiffAt_symm hy hd' (hq ▸ h_at hy)).contDiffWithinAt
  · intro x hx
    refine ⟨hI x hx, ?_⟩
    obtain ⟨e', he'⟩ := hI x hx
    have hd' : HasFDerivAt q (e' : _ →L[ℝ] _) (q.symm (q x)) := by
      rw [q.left_inv hx, hq, he']
      exact (((hf _ (hV hx)).contDiffAt (hU.mem_nhds (hV hx))).differentiableAt hk).hasFDerivAt
    simpa [← he', hq] using q.hasFDerivAt_symm (q.map_source hx) hd'

end EuclideanInverseFunction
