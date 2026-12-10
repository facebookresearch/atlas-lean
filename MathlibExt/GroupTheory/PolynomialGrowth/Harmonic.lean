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
its value at every point is the average of its values at the neighbours (counted with multiplicity
over the signed letters), and *Lipschitz* if its
differences along the edges of the Cayley graph are bounded. These functions form a real vector
space, which is the space `HL(G)` of B. Kleiner, *A new proof of Gromov's theorem on groups of
polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829, §4 (there written `𝒱`); see also
T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010, §1.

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

theorem letter_inv' (P : Generators G ι) (s : ι × Bool) :
    (letter P s)⁻¹ = letter P (s.1, !s.2) := by
  obtain ⟨i, b⟩ := s
  exact letter_inv P i b

theorem wordLength_mul_letter_le (P : Generators G ι) (x : G) (s : ι × Bool) :
    P.wordLength (x * letter P s) ≤ P.wordLength x + 1 :=
  (P.wordLength_mul_le _ _).trans (Nat.add_le_add_left (wordLength_letter_le P s) _)

theorem wordLength_le_mul_letter (P : Generators G ι) (x : G) (s : ι × Bool) :
    P.wordLength x ≤ P.wordLength (x * letter P s) + 1 := by
  have h := P.wordLength_mul_le (x * letter P s) (letter P s)⁻¹
  rw [mul_inv_cancel_right, P.wordLength_inv] at h
  exact h.trans (Nat.add_le_add_left (wordLength_letter_le P s) _)

/-- The (unnormalized) Laplacian of `f : G → ℝ` for the generating family `P`:
`Δf(x) = ∑ₛ (f (x * s) - f x)`, the sum over the signed letters `s` of `P`. -/
noncomputable def laplacian [Fintype ι] (P : Generators G ι) (f : G → ℝ) (x : G) : ℝ :=
  ∑ s : ι × Bool, (f (x * letter P s) - f x)

/-- A function `f : G → ℝ` is harmonic for `P` if its Laplacian vanishes everywhere, that is, its
value at each point is the mean of its values at the points `x * s`, the mean taken over the
`2 |ι|` signed letters `s` of `P`, counted with multiplicity. -/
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

/-- A function whose differences along the edges of the Cayley graph are at most `L` changes by at
most `L |x|_P` between `1` and `x`. -/
theorem abs_sub_one_le_mul_wordLength (P : Generators G ι) {f : G → ℝ} {L : ℝ}
    (hL : ∀ x s, |f (x * letter P s) - f x| ≤ L) (x : G) :
    |f x - f 1| ≤ L * P.wordLength x := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic x
  rw [hl.eq]
  clear hl
  induction l using List.reverseRecOn with
  | nil => simp [Generators.wordProd_nil]
  | append_singleton l s ih =>
    rw [Generators.wordProd_append, wordProd_singleton_eq_letter, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    calc |f (P.wordProd l * letter P s) - f 1|
        = |(f (P.wordProd l * letter P s) - f (P.wordProd l)) + (f (P.wordProd l) - f 1)| := by
          ring_nf
      _ ≤ |f (P.wordProd l * letter P s) - f (P.wordProd l)| + |f (P.wordProd l) - f 1| :=
          abs_add_le _ _
      _ ≤ L + L * l.length := add_le_add (hL _ s) ih
      _ = L * l.length + L := add_comm _ _

/-- A function invariant under right multiplication by every signed letter is invariant under
right multiplication by every element. -/
theorem apply_mul_eq_of_forall_letter (P : Generators G ι) {f : G → ℝ}
    (h : ∀ x s, f (x * letter P s) = f x)
    (x g : G) : f (x * g) = f x := by
  obtain ⟨l, rfl⟩ := P.wordProd_surjective g
  induction l generalizing x with
  | nil => simp [Generators.wordProd_nil]
  | cons s l ih =>
    obtain ⟨i, b⟩ := s
    rw [Generators.wordProd_cons, ← mul_assoc, ih]
    exact h x (i, b)

/-- **Maximum principle.** A harmonic function that attains its maximum is constant. -/
theorem IsHarmonic.eq_of_isMaxOn [Fintype ι] {P : Generators G ι} {f : G → ℝ}
    (hf : IsHarmonic P f) {x₀ : G}
    (hmax : ∀ x, f x ≤ f x₀) (x : G) : f x = f x₀ := by
  have key : ∀ y, f y = f x₀ → ∀ s, f (y * letter P s) = f x₀ := by
    intro y hy s
    have hsum := hf y
    unfold laplacian at hsum
    have hle : ∀ t ∈ (Finset.univ : Finset (ι × Bool)), f (y * letter P t) - f y ≤ 0 :=
      fun t _ => by rw [hy]; linarith [hmax (y * letter P t)]
    have := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum s (Finset.mem_univ s)
    linarith
  have hconst : ∀ g, f (x₀ * g) = f x₀ := by
    intro g
    obtain ⟨l, rfl⟩ := P.wordProd_surjective g
    induction l using List.reverseRecOn with
    | nil => simp [Generators.wordProd_nil]
    | append_singleton l s ih =>
      rw [Generators.wordProd_append, wordProd_singleton_eq_letter, ← mul_assoc]
      exact key _ ih s
  simpa using hconst (x₀⁻¹ * x)

end MathlibExt.GroupTheory.PolynomialGrowth
