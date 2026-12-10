/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GroupTheory.GroupGrowth

/-!
# Lipschitz harmonic functions on a finitely generated group

Let `P` be a finite generating family of a group `G`. The signed letters of `P` are the
generators and their inverses, indexed by `ι × Bool`. A function `f : G → ℝ` is *harmonic* (for
the simple random walk on the Cayley graph, with right multiplication by the signed letters) if
its value at every point is the average of its values at the neighbours, and *Lipschitz* if its
differences along the edges of the Cayley graph are bounded. These functions form a real vector
space, which is the space `HL(G)` of B. Kleiner, *A new proof of Gromov's theorem on groups of
polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829, §1.

## Main definitions

* `MathlibExt.GroupTheory.PolynomialGrowth.letter`: the signed letters of a generating family.
* `MathlibExt.GroupTheory.PolynomialGrowth.laplacian`: the (unnormalized) Laplacian
  `Δf(x) = ∑ₛ (f (x s) - f x)`.
* `MathlibExt.GroupTheory.PolynomialGrowth.IsHarmonic`: `Δf = 0` everywhere.
* `MathlibExt.GroupTheory.PolynomialGrowth.IsLipschitz`: bounded differences along edges.
* `MathlibExt.GroupTheory.PolynomialGrowth.lipschitzHarmonic`: the subspace of Lipschitz
  harmonic functions.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.IsHarmonic.comp_mul_left` and
  `MathlibExt.GroupTheory.PolynomialGrowth.IsLipschitz.comp_mul_left`: left translations
  preserve both conditions.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Group

variable {G ι : Type*} [Group G]

/-- The signed letter of a generating family `P` indexed by `s = (i, b)`: the generator `P.val i`
if `b` is `true` and its inverse otherwise. -/
def letter (P : Generators G ι) (s : ι × Bool) : G :=
  cond s.2 (P.val s.1) (P.val s.1)⁻¹

theorem wordProd_singleton_eq_letter (P : Generators G ι) (s : ι × Bool) :
    P.wordProd [s] = letter P s := by
  obtain ⟨i, b⟩ := s
  exact P.wordProd_singleton i b

theorem wordLength_letter_le (P : Generators G ι) (s : ι × Bool) :
    P.wordLength (letter P s) ≤ 1 := by
  rw [← wordProd_singleton_eq_letter]
  exact P.wordLength_wordProd_le [s]

theorem letter_inv (P : Generators G ι) (i : ι) (b : Bool) :
    (letter P (i, b))⁻¹ = letter P (i, !b) := by
  cases b <;> simp [letter]

/-- The (unnormalized) Laplacian of `f : G → ℝ` for the generating family `P`:
`Δf(x) = ∑ₛ (f (x * s) - f x)`, the sum over the signed letters `s` of `P`. -/
noncomputable def laplacian [Fintype ι] (P : Generators G ι) (f : G → ℝ) (x : G) : ℝ :=
  ∑ s : ι × Bool, (f (x * letter P s) - f x)

/-- A function `f : G → ℝ` is harmonic for `P` if its Laplacian vanishes everywhere, that is, its
value at each point is the mean of its values at the `2 |ι|` neighbours `x * s`. -/
def IsHarmonic [Fintype ι] (P : Generators G ι) (f : G → ℝ) : Prop :=
  ∀ x, laplacian P f x = 0

/-- A function `f : G → ℝ` is Lipschitz for `P` if its differences along the edges `x — x * s`
of the Cayley graph are bounded. -/
def IsLipschitz (P : Generators G ι) (f : G → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x s, |f (x * letter P s) - f x| ≤ C

theorem laplacian_add [Fintype ι] (P : Generators G ι) (f g : G → ℝ) (x : G) :
    laplacian P (f + g) x = laplacian P f x + laplacian P g x := by
  simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem laplacian_smul [Fintype ι] (P : Generators G ι) (c : ℝ) (f : G → ℝ) (x : G) :
    laplacian P (c • f) x = c * laplacian P f x := by
  simp only [laplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem laplacian_const [Fintype ι] (P : Generators G ι) (c : ℝ) (x : G) :
    laplacian P (fun _ => c) x = 0 := by
  simp [laplacian]

theorem laplacian_comp_mul_left [Fintype ι] (P : Generators G ι) (f : G → ℝ) (g x : G) :
    laplacian P (fun y => f (g * y)) x = laplacian P f (g * x) := by
  simp only [laplacian, mul_assoc]

theorem IsHarmonic.comp_mul_left [Fintype ι] {P : Generators G ι} {f : G → ℝ}
    (hf : IsHarmonic P f) (g : G) : IsHarmonic P (fun y => f (g * y)) := fun x => by
  rw [laplacian_comp_mul_left]
  exact hf (g * x)

theorem IsLipschitz.comp_mul_left {P : Generators G ι} {f : G → ℝ} (hf : IsLipschitz P f)
    (g : G) : IsLipschitz P (fun y => f (g * y)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x s => by simpa only [mul_assoc] using hC (g * x) s⟩

theorem isLipschitz_zero (P : Generators G ι) : IsLipschitz P 0 :=
  ⟨0, fun _ _ => by simp⟩

theorem IsLipschitz.add {P : Generators G ι} {f g : G → ℝ} (hf : IsLipschitz P f)
    (hg : IsLipschitz P g) : IsLipschitz P (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun x s => ?_⟩
  calc |(f + g) (x * letter P s) - (f + g) x|
      = |(f (x * letter P s) - f x) + (g (x * letter P s) - g x)| := by
        simp only [Pi.add_apply]; ring_nf
    _ ≤ |f (x * letter P s) - f x| + |g (x * letter P s) - g x| := abs_add_le _ _
    _ ≤ C + D := add_le_add (hC x s) (hD x s)

theorem IsLipschitz.smul {P : Generators G ι} {f : G → ℝ} (hf : IsLipschitz P f) (c : ℝ) :
    IsLipschitz P (c • f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|c| * C, fun x s => ?_⟩
  calc |(c • f) (x * letter P s) - (c • f) x| = |c| * |f (x * letter P s) - f x| := by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hC x s) (abs_nonneg c)

/-- The real vector space `HL(G)` of Lipschitz harmonic functions for the generating
family `P`. -/
def lipschitzHarmonic [Fintype ι] (P : Generators G ι) : Submodule ℝ (G → ℝ) where
  carrier := {f | IsHarmonic P f ∧ IsLipschitz P f}
  add_mem' {f g} hf hg :=
    ⟨fun x => by rw [laplacian_add, hf.1 x, hg.1 x, add_zero], hf.2.add hg.2⟩
  zero_mem' := ⟨fun x => by simp [laplacian], isLipschitz_zero P⟩
  smul_mem' c f hf := ⟨fun x => by rw [laplacian_smul, hf.1 x, mul_zero], hf.2.smul c⟩

theorem mem_lipschitzHarmonic [Fintype ι] {P : Generators G ι} {f : G → ℝ} :
    f ∈ lipschitzHarmonic P ↔ IsHarmonic P f ∧ IsLipschitz P f :=
  Iff.rfl

theorem const_mem_lipschitzHarmonic [Fintype ι] (P : Generators G ι) (c : ℝ) :
    (fun _ : G => c) ∈ lipschitzHarmonic P :=
  ⟨fun x => laplacian_const P c x, ⟨0, fun _ _ => by simp⟩⟩

theorem comp_mul_left_mem_lipschitzHarmonic [Fintype ι] {P : Generators G ι} {f : G → ℝ}
    (hf : f ∈ lipschitzHarmonic P) (g : G) : (fun y => f (g * y)) ∈ lipschitzHarmonic P :=
  ⟨hf.1.comp_mul_left g, hf.2.comp_mul_left g⟩

end MathlibExt.GroupTheory.PolynomialGrowth
