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

end AffineBilinearBiasTest
