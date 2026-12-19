/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AffineBilinearBias
public import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parallel affine lines can give different one-bit laws

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 5.13, p. 139, uses balance for binary linear words. The
translated-plane and line examples below check signed bilinear bias, not the linear code. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace AffineBilinearBiasTest

open MathlibExt.Probability.AffineBilinearBias Finset Module
local notation "F" => ZMod 2

/-- **A plane and two parallel lines not through the origin.** Choose independently uniform
points $(s,t,1)$ and $(u,z,1)$ in binary three-space. For $z=0$ the ordinary dot product is
$su+1$ and six of eight pairs output one. Translating the second line to $z=1$ adds the
term $t$, making four pairs output one. The restricted bilinear part $su$ never changes.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Definition 6.1, p. 168, compares output to uniform; the explicit
shifted sources and probabilities here diagnose the separate affine calculation. -/
theorem parallel_lines :
    let left := fun x : F × F ↦ (x.1,x.2,(1 : F))
    let right := fun z u : F ↦ (u,z,(1 : F))
    let dot := fun x y : F × F × F ↦ x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
    let f := fun z x u ↦ dot (left x) (right z u)
    Function.Injective left ∧ (∀ z, Function.Injective (right z)) ∧
      (∀ x, x ∈ Set.range left ↔ x.2.2 = 1) ∧
      (∀ z y, y ∈ Set.range (right z) ↔ y.2.1 = z ∧ y.2.2 = 1) ∧
      #{p : (F × F) × F | f 0 p.1 p.2 = 1} = 6 ∧ #{p : (F × F) × F | f 1 p.1 p.2 = 1} = 4 ∧
        bias (f 0) = -1/2 ∧ bias (f 1) = 0 := by
  intro left right dot f
  have h0 : #{p : (F × F) × F | f 0 p.1 p.2 = 1} = 6 := by decide
  have h1 : #{p : (F × F) × F | f 1 p.1 p.2 = 1} = 4 := by decide
  refine ⟨fun x y h ↦ congrArg (fun z : F × F × F ↦ (z.1,z.2.1)) h,
    fun z x y h ↦ congrArg Prod.fst h, ?_, ?_, h0,h1, ?_, ?_⟩
  · rintro ⟨s,t,v⟩; constructor
    · rintro ⟨x,hx⟩; exact (congrArg (Prod.snd ∘ Prod.snd) hx).symm
    · rintro rfl; exact ⟨(s,t),rfl⟩
  · rintro z ⟨s,t,v⟩; constructor
    · rintro ⟨u,h⟩; exact ⟨(congrArg (Prod.fst ∘ Prod.snd) h).symm,
        (congrArg (Prod.snd ∘ Prod.snd) h).symm⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨s,rfl⟩
  · have H := (counts (f 0) 1).1; rw [h0] at H; norm_num [sign,Fintype.card_prod] at H; linarith
  · have H := (counts (f 1) 1).1; rw [h1] at H; norm_num [sign,Fintype.card_prod] at H; linarith

/-- **A nonzero preimage reverses the sign even with zero constant.** Over the two-element
field, $xy+x+y$ has restricted linear map $x\mapsto(y\mapsto xy)$. The right offset is the
identity functional, whose preimage is one. The left offset there is one as well, so the
signed bias is negative despite the zero constant term.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 5.13, p. 139, concerns linear balance. The preimage sign
and exact bias in this two-offset example use the affine rank law proved here. -/
theorem preimage_sign :
    let B := LinearMap.mul F F
    let l := LinearMap.id (R := F) (M := F)
    bias (form B l l 0) = -1/2 := by
  intro B l
  have hpre : B 1 = l := LinearMap.ext fun y ↦ one_mul y
  have hker : B.ker ≤ l.ker := by
    intro x hx; have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) 1
    simpa [B,l] using h
  have H := (rank_law B l l 0).2 1 hpre; rw [ite_eq_left hker] at H
  have hf : B.ker = ⊥ := le_antisymm (by simpa [l] using hker) bot_le
  have rank := B.finrank_range_add_finrank_ker; rw [hf] at rank; simp at rank
  simpa [rank,sign,l] using H

/-! ### The same parallel-lines values through the affine adapters -/

open scoped Classical in
/-- The ordinary dot product on binary three-space, as a bilinear map. -/
noncomputable def dotM : (F × F × F) →ₗ[F] Dual F (F × F × F) :=
  LinearMap.mk₂ F (fun x y ↦ x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Directions of the plane: last coordinate zero. -/
noncomputable def planeDir : Submodule F (F × F × F) :=
  LinearMap.ker ((LinearMap.snd F F F).comp (LinearMap.snd F F (F × F)))
/-- Directions of the lines: last two coordinates zero. -/
noncomputable def lineDir : Submodule F (F × F × F) := LinearMap.ker (LinearMap.snd F F (F × F))

private lemma mem_planeDir (x : F × F × F) : x ∈ planeDir ↔ x.2.2 = 0 := Iff.rfl
private lemma mem_lineDir (y : F × F × F) : y ∈ lineDir ↔ y.2 = 0 := Iff.rfl

noncomputable instance : Fintype planeDir := Fintype.ofFinite _
noncomputable instance : Fintype lineDir := Fintype.ofFinite _

private lemma lineDir_finrank : finrank F lineDir = 1 := by
  have h := (LinearMap.snd F F (F × F)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr Prod.snd_surjective, finrank_top] at h
  simp only [Module.finrank_prod, Module.finrank_self] at h
  change _ + finrank F lineDir = _ at h
  omega

-- With the line through `(0,0,1)`, the adapters give bias `-1/2`, as in `parallel_lines`.
example : letI := Fintype.ofEquiv planeDir (cosetEquiv planeDir ((0, 0, 1) : F × F × F))
    letI := Fintype.ofEquiv lineDir (cosetEquiv lineDir ((0, 0, 1) : F × F × F))
    bias (fun (z : {x : F × F × F // x - (0, 0, 1) ∈ planeDir})
      (w : {y : F × F × F // y - (0, 0, 1) ∈ lineDir}) ↦ dotM z.val w.val) = -1/2 := by
  rw [coset_bias]
  have H := (translates dotM planeDir lineDir (0, 0, 1) (0, 0, 1)).2 0 (by
    ext y; obtain ⟨⟨y1, y2, y3⟩, hy⟩ := y
    simp only [mem_lineDir, Prod.mk_eq_zero] at hy
    simp [dotM, hy.1, hy.2])
  rw [H]; split_ifs with hc
  swap
  · exact absurd (by
      intro x _; obtain ⟨⟨x1, x2, x3⟩, hx⟩ := x
      simp only [mem_planeDir] at hx; simp [dotM, hx]) hc
  set B := (dotM.domRestrict planeDir).compl₂ lineDir.subtype
  have hr : finrank F B.range = 1 := by
    have le : finrank F B.range ≤ 1 := by
      rw [← lineDir_finrank, ← Subspace.dual_finrank_eq]; exact Submodule.finrank_le _
    have ne : B.range ≠ ⊥ := by
      intro h
      have h0 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.range_eq_bot.mp h)
        ⟨(1, 0, 0), by simp [mem_planeDir]⟩) ⟨(1, 0, 0), by simp [mem_lineDir]⟩
      simp [B, dotM] at h0
    have := mt Submodule.finrank_eq_zero.mp ne; omega
  rw [hr]; norm_num [dotM, sign]

-- Moving the line to `(0,1,1)` adds the term `t`, and the adapters give bias `0`.
example : letI := Fintype.ofEquiv planeDir (cosetEquiv planeDir ((0, 0, 1) : F × F × F))
    letI := Fintype.ofEquiv lineDir (cosetEquiv lineDir ((0, 1, 1) : F × F × F))
    bias (fun (z : {x : F × F × F // x - (0, 0, 1) ∈ planeDir})
      (w : {y : F × F × F // y - (0, 1, 1) ∈ lineDir}) ↦ dotM z.val w.val) = 0 := by
  rw [coset_bias]
  have H := (translates dotM planeDir lineDir (0, 0, 1) (0, 1, 1)).2 0 (by
    ext y; obtain ⟨⟨y1, y2, y3⟩, hy⟩ := y
    simp only [mem_lineDir, Prod.mk_eq_zero] at hy
    simp [dotM, hy.1, hy.2])
  rw [H]; split_ifs with hk
  swap
  · rfl
  exfalso
  have hx : (⟨(0, 1, 0), by simp [mem_planeDir]⟩ : planeDir) ∈
      ((dotM.domRestrict planeDir).compl₂ lineDir.subtype).ker := by
    rw [LinearMap.mem_ker]; ext y; obtain ⟨⟨y1, y2, y3⟩, hy⟩ := y
    simp only [mem_lineDir, Prod.mk_eq_zero] at hy
    simp [dotM, hy.1, hy.2]
  have := hk hx; rw [LinearMap.mem_ker] at this
  simp [dotM] at this

/-! ### A right offset outside the range, and a rank-zero singleton -/

-- `B(x)(y₁,y₂) = x*y₁` and `r(y₁,y₂) = y₂`: the right offset misses the range, so bias `0`.
example : bias (form (LinearMap.smulRight (LinearMap.id (R := F) (M := F))
    (LinearMap.fst F F F)) 0 (LinearMap.snd F F F) 0) = 0 := by
  refine (rank_law _ _ _ _).1 ?_
  rintro ⟨x, hx⟩
  have := LinearMap.congr_fun hx (0, 1)
  simp at this

-- With rank zero on a singleton and constant `1`, the bias is `-1` and the output is always one.
example : bias (form (0 : Unit →ₗ[F] Dual F Unit) 0 0 1) = -1 ∧
    (#{z : Unit × Unit | form (0 : Unit →ₗ[F] Dual F Unit) 0 0 1 z.1 z.2 = 1} : ℝ) /
      ((Fintype.card Unit : ℝ) * Fintype.card Unit) = 1 := by
  have H := (rank_law (0 : Unit →ₗ[F] Dual F Unit) 0 0 1).2 () rfl
  have hb : bias (form (0 : Unit →ₗ[F] Dual F Unit) 0 0 1) = -1 := by
    rw [H]; split_ifs with hc
    · rw [LinearMap.range_zero, finrank_bot]; norm_num [sign]
    · exact absurd (fun x _ ↦ by simp) hc
  refine ⟨hb, ?_⟩
  have := (counts (form (0 : Unit →ₗ[F] Dual F Unit) 0 0 1) 1).2
  rw [this, hb]; norm_num [sign]

end AffineBilinearBiasTest
