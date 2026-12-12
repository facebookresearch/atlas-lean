/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform coordinates of a subspace source

Coordinate evaluations separate the points of a subspace, so a subfamily of them is a basis
of its dual. Reading precisely these coordinates identifies the random word with a uniform
message; the unobserved coordinates are linear functions of that same message.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January
2007 author web draft, Definition 16.36 and Example 16.37, p. 305,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Only the generalized bit-fixing and
linear-subspace assertions are used here, not the subsequent biased-coin discussion.
-/

public section

namespace Cslib.Probability.SubspaceSource

open Module Submodule
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)
open scoped ENNReal

/-- **A subspace admits a complete set of independent coordinate readings.**
Let $W$ be a linear subspace of $F^n$ for a field $F$, and put $k=\dim_F W$. Some $k$ distinct
coordinate indices give a linear equivalence from $W$ onto $F^k$ by restriction alone.
Consequently its inverse restores every coordinate of every word in $W$. No assumption on
characteristic or cardinality of $F$ is needed, and $k=0$ is allowed.

Source: Arora and Barak, 8 January 2007 draft, Example 16.37, p. 305,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source identifies a uniform binary
$k$-dimensional subspace as a generalized bit-fixing source. The linear equivalence using actual
coordinate positions is proved here over any field; no algorithm for choosing them is asserted. -/
theorem exists_reading {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    ∃ (i : Fin (finrank F W) ↪ Fin n) (e : W ≃ₗ[F] (Fin (finrank F W) → F)),
      ∀ w j, e w j = w.val (i j) := by
  classical
  let c (j : Fin n) : Dual F W := (LinearMap.proj j).comp W.subtype
  have hs : span F (Set.range c) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro w hw
    have hne : ∃ j, w.val j ≠ 0 := by
      by_contra! h; exact hw (Subtype.ext (funext h))
    obtain ⟨j,hj⟩ := hne; exact ⟨c j, ⟨j, rfl⟩, hj⟩
  obtain ⟨J, q, hq, hsp, hli⟩ := exists_linearIndependent' F c
  let _ : Finite J := Finite.of_injective q hq
  let _ := Fintype.ofFinite J
  let b : Basis J F (Dual F W) := Basis.mk hli (hsp.trans hs).ge
  let p := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans Subspace.dual_finrank_eq)
  let b' := b.reindex p
  let e := (Module.evalEquiv F W).trans b'.dualBasis.equivFun
  refine ⟨⟨q ∘ p.symm, hq.comp p.symm.injective⟩, e, fun w j ↦ ?_⟩
  rw [show e w j = b'.dualBasis.equivFun (Module.evalEquiv F W w) j from rfl,
    Basis.dualBasis_equivFun, Basis.reindex_apply, Basis.mk_apply]
  rfl

private theorem map_at {A B : Type*} (p : PMF A) (f : A → B) (hf : Function.Injective f) (a : A) :
    (p.map f) (f a) = p a := by
  classical
  simp [PMF.map_apply, hf.eq_iff]

private theorem map_off {A B : Type*} (p : PMF A) (f : A → B) (b : B) (h : b ∉ Set.range f) :
    (p.map f) b = 0 := by
  classical
  simp [PMF.map_apply, show ∀ x, b ≠ f x from fun x he ↦ h ⟨x, he.symm⟩]

/-- **Uniform free bits with deterministic completion have exact min-entropy.**
Take $k$ independent uniform binary symbols and deterministically complete them to an $n$-bit
word $g(u)$. Suppose projection onto $k$ specified distinct coordinates recovers $u$ for every
choice of the free bits. The resulting law has that uniform marginal and min-entropy exactly
$k$ bits: $k$ is the greatest real $s$ for which every atom is at most $2^{-s}$. No linearity
of $g$ is assumed, and an empty collection of free bits gives min-entropy zero.

Source: Arora and Barak, 8 January 2007 draft, Definition 16.36 and Example 16.37, p. 305,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives $k$ bits of min-entropy
when the other coordinates are determined by the $k$ uniform coordinates. Here the distribution
is expressed as a pushforward and the base-two atom bound is proved sharp. -/
theorem completion_entropy {n k : ℕ} (i : Fin k ↪ Fin n)
    (g : (Fin k → ZMod 2) → Fin n → ZMod 2) (hg : ∀ u j, g u (i j) = u j) :
    let p := (uniformOfFintype (Fin k → ZMod 2)).map g
    p.map (fun w ↦ w ∘ i) = uniformOfFintype (Fin k → ZMod 2) ∧
      IsGreatest {s : ℝ | ∀ w, (p w).toReal ≤ (2 : ℝ) ^ (-s)} (k : ℝ) := by
  intro p
  let U := uniformOfFintype (Fin k → ZMod 2)
  have left (u) : g u ∘ i = u := funext (hg u)
  have hinj : Function.Injective g := Function.LeftInverse.injective (g := fun w ↦ w ∘ i) left
  have hmass (u) : (p (g u)).toReal = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [show p (g u) = U u from map_at U g hinj u]
    simp [U, uniformOfFintype_apply, ZMod.card, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · change (U.map g).map (fun w ↦ w ∘ i) = U
    rw [PMF.map_comp, show (fun w ↦ w ∘ i) ∘ g = id from funext left, PMF.map_id]
  · constructor
    · intro w; by_cases h : w ∈ Set.range g
      · obtain ⟨u,rfl⟩ := h; exact (hmass _).le
      · rw [show p w = 0 from map_off U g w h, ENNReal.toReal_zero]; positivity
    · intro s hs
      have h := (hmass (fun _ ↦ 0)).symm.le.trans (hs (g (fun _ ↦ 0)))
      exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h)

/-- **Determinism on the support of a uniform coordinate projection.**
For a law $p$ on binary words of length $n$, suppose its projection onto $k$ specified distinct
positions is uniform and a function $g$ reconstructs each positive-probability word from those
positions. Then $p$ is exactly the law obtained by applying $g$ to a uniform $k$-bit word.
Its base-two min-entropy is $k$. No reconstruction condition is imposed on words of mass zero.

Source: Arora and Barak, 8 January 2007 draft, Definition 16.36 and Example 16.37, p. 305,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states the min-entropy of a
generalized bit-fixing source. Here the result starts from its marginal law and recovers the
full law using only the reconstruction property on its support. -/
theorem marginal_entropy {n k : ℕ} (p : PMF (Fin n → ZMod 2)) (i : Fin k ↪ Fin n)
    (g : (Fin k → ZMod 2) → Fin n → ZMod 2)
    (hm : p.map (fun w ↦ w ∘ i) = uniformOfFintype (Fin k → ZMod 2))
    (hfix : ∀ w ∈ p.support, g (w ∘ i) = w) :
    (uniformOfFintype (Fin k → ZMod 2)).map g = p ∧
      IsGreatest {s : ℝ | ∀ w, (p w).toReal ≤ (2 : ℝ) ^ (-s)} (k : ℝ) := by
  classical
  let proj (w : Fin n → ZMod 2) := w ∘ i
  have hg (u : Fin k → ZMod 2) (j : Fin k) : g u (i j) = u j := by
    have h : u ∈ (p.map proj).support := by
      rw [show p.map proj = _ from hm, PMF.mem_support_iff, uniformOfFintype_apply]
      simp
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact congrFun (hfix w hw) (i j)
  have heq : (uniformOfFintype (Fin k → ZMod 2)).map g = p := by
    rw [← hm, PMF.map_comp]
    conv_rhs => rw [← p.map_id]
    ext w
    simp only [PMF.map_apply]
    apply tsum_congr; intro y
    by_cases h : y ∈ p.support
    · by_cases he : w = y <;> simp [hfix y h, he]
    · simp [(PMF.mem_support_iff p y).not.mp h |> not_ne_iff.mp]
  exact ⟨heq, heq ▸ (completion_entropy i g hg).2⟩

/-- **Uniform binary subspaces are generalized bit-fixing sources.**
Let $W\subseteq\mathbb F_2^n$ be a linear subspace of dimension $k$. A uniform word of $W$ can
be sampled by choosing $k$ independent uniform bits and applying a deterministic linear encoder.
Some $k$ distinct original coordinates read those bits back in order, so the other coordinates
are determined by them. The distribution on ambient words has min-entropy $k$ in base two,
including for the zero subspace. No set of coordinates is specified in advance.

Source: Arora and Barak, 8 January 2007 draft, Definition 16.36 and Example 16.37, p. 305,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states both the entropy value
and the generalized bit-fixing interpretation for a uniform binary subspace. Here the sampler,
projection and sharp atom bound are proved jointly. -/
theorem uniform_subspace {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype W] :
    let k := finrank (ZMod 2) W
    let p := (uniformOfFintype W).map Subtype.val
    ∃ (i : Fin k ↪ Fin n) (g : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
      (∀ u j, g u (i j) = u j) ∧ (uniformOfFintype (Fin k → ZMod 2)).map g = p ∧
      p.map (fun w ↦ w ∘ i) = uniformOfFintype (Fin k → ZMod 2) ∧
      IsGreatest {s : ℝ | ∀ w, (p w).toReal ≤ (2 : ℝ) ^ (-s)} (k : ℝ) := by
  intro k p
  obtain ⟨i,e,he⟩ := exists_reading W
  let g := W.subtype.comp e.symm.toLinearMap
  have hg (u : Fin k → ZMod 2) (j) : g u (i j) = u j :=
    (he (e.symm u) j).symm.trans (congrFun (e.apply_symm_apply u) j)
  have heq : (uniformOfFintype (Fin k → ZMod 2)).map g = p := by
    change (uniformOfFintype _).map (Subtype.val ∘ e.symm.toEquiv) = _
    rw [← PMF.map_comp, uniformOfFintype_map_equiv]
  refine ⟨i, g, hg, heq, ?_⟩
  rw [← heq]; exact completion_entropy i g hg

end Cslib.Probability.SubspaceSource
