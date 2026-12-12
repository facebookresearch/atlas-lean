/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measurement scales, invariance and graphical expressiveness

Stevens's admissible recodings and permissible statements, together with Mackinlay's
criterion that a graphical sentence encode all and only the intended facts.
-/

public section

namespace Cslib.Visualization

/-- Stevens's measurement scale type has four cases: nominal, ordinal, interval and ratio. -/
inductive ScaleType
  | nominal
  | ordinal
  | interval
  | ratio

/-- Bundled definitions of measurement scales and graphical expressiveness. A scale on a type
`Object` of objects is a function $\mathrm{Object} \to \mathbb{R}$. For each scale type,
`admissible` is a subgroup of the permutations of $\mathbb{R}$: all of them for nominal, the
strictly increasing ones for ordinal, $x \mapsto ax + b$ with $0 < a$ for interval and
$x \mapsto ax$ with $0 < a$ for ratio, nested from ratio up to nominal. A statement $P$ is
`permissible` when $P(f \circ s) \leftrightarrow P(s)$, a statistic $T$ is `invariant` when
$T(f \circ s) = T(s)$, and a real statistic $T$ is `equivariant` when $T(f \circ s) = f(T(s))$, each
for every scale $s$ and admissible $f$. A set of facts is `expressible` in a language of sentences,
under a semantics that assigns each sentence its set of encoded facts, when some sentence of the
language encodes exactly that set. -/
structure ScaleEncodingDefinitions (Object Value Sentence Fact : Type*) where
  admissible : ScaleType → Subgroup (Equiv.Perm ℝ)
  nominal_eq_top : admissible .nominal = ⊤
  ordinal_iff : ∀ (f : Equiv.Perm ℝ), f ∈ admissible .ordinal ↔ StrictMono f
  interval_iff : ∀ (f : Equiv.Perm ℝ), f ∈ admissible .interval ↔
    ∃ (a b : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x + b
  ratio_iff : ∀ (f : Equiv.Perm ℝ), f ∈ admissible .ratio ↔
    ∃ (a : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x
  nested : admissible .ratio ≤ admissible .interval ∧
    admissible .interval ≤ admissible .ordinal ∧
    admissible .ordinal ≤ admissible .nominal
  permissible : ScaleType → ((Object → ℝ) → Prop) → Prop
  permissible_iff : ∀ (k : ScaleType) (P : (Object → ℝ) → Prop),
    permissible k P ↔ ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
      f ∈ admissible k → (P (f ∘ s) ↔ P s)
  invariant : ScaleType → ((Object → ℝ) → Value) → Prop
  invariant_iff : ∀ (k : ScaleType) (T : (Object → ℝ) → Value),
    invariant k T ↔ ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
      f ∈ admissible k → T (f ∘ s) = T s
  equivariant : ScaleType → ((Object → ℝ) → ℝ) → Prop
  equivariant_iff : ∀ (k : ScaleType) (T : (Object → ℝ) → ℝ),
    equivariant k T ↔ ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
      f ∈ admissible k → T (f ∘ s) = f (T s)
  expressible : Set Sentence → (Sentence → Set Fact) → Set Fact → Prop
  expressible_iff : ∀ (language : Set Sentence) (encodes : Sentence → Set Fact)
      (facts : Set Fact),
    expressible language encodes facts ↔
      ∃ (sentence : Sentence), sentence ∈ language ∧
        facts ⊆ encodes sentence ∧ encodes sentence ⊆ facts

-- The strictly increasing permutations of the reals.
private def ordinalRecodings : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | StrictMono f}
  one_mem' := by
    change StrictMono ⇑(1 : Equiv.Perm ℝ)
    rw [Equiv.Perm.coe_one]
    exact strictMono_id
  mul_mem' {f g} hf hg := by
    change StrictMono ⇑(f * g)
    rw [Equiv.Perm.coe_mul]
    exact StrictMono.comp hf hg
  inv_mem' {f} hf := by
    change StrictMono ⇑f⁻¹
    intro a b hab
    have hf' : StrictMono ⇑f := hf
    have hfx : ∀ y, f (f⁻¹ y) = y := fun y ↦ Equiv.apply_symm_apply f y
    rw [← hf'.lt_iff_lt, hfx, hfx]
    exact hab

-- The positive affine permutations of the reals.
private def intervalRecodings : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ (a b : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x + b}
  one_mem' := ⟨1, 0, one_pos, fun x ↦ by rw [Equiv.Perm.one_apply, one_mul, add_zero]⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨a, b, ha, hfa⟩ := hf
    obtain ⟨c, d, hc, hgc⟩ := hg
    exact ⟨a * c, a * d + b, mul_pos ha hc, fun x ↦ by
      rw [Equiv.Perm.mul_apply, hgc, hfa]
      ring⟩
  inv_mem' {f} hf := by
    obtain ⟨a, b, ha, hfa⟩ := hf
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_pos.mpr ha, fun x ↦ ?_⟩
    have h : a * f⁻¹ x + b = x := by
      rw [← hfa]
      exact Equiv.apply_symm_apply f x
    calc f⁻¹ x = a⁻¹ * (a * f⁻¹ x) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ = a⁻¹ * (x - b) := by rw [eq_sub_of_add_eq h]
      _ = a⁻¹ * x + -(a⁻¹ * b) := by ring

-- The positive scalings of the reals.
private def ratioRecodings : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ (a : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x}
  one_mem' := ⟨1, one_pos, fun x ↦ by rw [Equiv.Perm.one_apply, one_mul]⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨a, ha, hfa⟩ := hf
    obtain ⟨c, hc, hgc⟩ := hg
    exact ⟨a * c, mul_pos ha hc, fun x ↦ by rw [Equiv.Perm.mul_apply, hgc, hfa, mul_assoc]⟩
  inv_mem' {f} hf := by
    obtain ⟨a, ha, hfa⟩ := hf
    refine ⟨a⁻¹, inv_pos.mpr ha, fun x ↦ ?_⟩
    have h : a * f⁻¹ x = x := by
      rw [← hfa]
      exact Equiv.apply_symm_apply f x
    calc f⁻¹ x = a⁻¹ * (a * f⁻¹ x) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ = a⁻¹ * x := by rw [h]

-- The admissible recodings of each scale type.
private def admissibleRecodings : ScaleType → Subgroup (Equiv.Perm ℝ)
  | .nominal => ⊤
  | .ordinal => ordinalRecodings
  | .interval => intervalRecodings
  | .ratio => ratioRecodings

/-- **Measurement scales, invariance and graphical expressiveness.** Construct the bundled
`ScaleEncodingDefinitions` for arbitrary types of objects, statistic outputs, graphical sentences
and facts, with no finiteness or nonemptiness assumptions. Scales are real-valued assignments.
Admissible recodings form nested subgroups of real permutations: nominal admits every bijection,
ordinal admits strictly increasing bijections, interval admits `x ↦ a * x + b` with `0 < a`,
and ratio admits `x ↦ a * x` with `0 < a`.

The ordinal recodings are strictly increasing bijections of the reals. Permissibility preserves a
statement's truth under the same admissible recoding of every value, for every assignment.
Statistic invariance preserves its output; real-valued location equivariance instead requires the
output to be recoded by that same transformation.

A language is a set of sentences and its semantics assigns a set of facts to each sentence.
A target set is expressible exactly when some sentence in the language encodes every target fact
and no additional fact.

Sources: S. S. Stevens, "On the theory of scales of measurement", Science 103(2684):677–680
(1946), Table 1 and pp. 678–679, https://doi.org/10.1126/science.103.2684.677;
J. Mackinlay, "Automating the design of graphical presentations of relational information",
ACM Transactions on Graphics 5(2):110–141 (1986), §5 (expressiveness) and §6 (effectiveness),
https://doi.org/10.1145/22949.22950. -/
def scalesInvarianceExpressiveness (Object Value Sentence Fact : Type*) :
    ScaleEncodingDefinitions Object Value Sentence Fact where
  admissible := admissibleRecodings
  nominal_eq_top := rfl
  ordinal_iff _ := Iff.rfl
  interval_iff _ := Iff.rfl
  ratio_iff _ := Iff.rfl
  nested := by
    refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_, fun f _ ↦ Subgroup.mem_top f⟩
    · obtain ⟨a, ha, hfa⟩ := (hf : ∃ (a : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x)
      exact (⟨a, 0, ha, fun x ↦ by rw [hfa, add_zero]⟩ :
        ∃ (a b : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x + b)
    · obtain ⟨a, b, ha, hfa⟩ := (hf : ∃ (a b : ℝ), 0 < a ∧ ∀ (x : ℝ), f x = a * x + b)
      change StrictMono ⇑f
      intro x y hxy
      rw [hfa x, hfa y]
      linarith [mul_lt_mul_of_pos_left hxy ha]
  permissible k P := ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
    f ∈ admissibleRecodings k → (P (f ∘ s) ↔ P s)
  permissible_iff _ _ := Iff.rfl
  invariant k T := ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
    f ∈ admissibleRecodings k → T (f ∘ s) = T s
  invariant_iff _ _ := Iff.rfl
  equivariant k T := ∀ (s : Object → ℝ) (f : Equiv.Perm ℝ),
    f ∈ admissibleRecodings k → T (f ∘ s) = f (T s)
  equivariant_iff _ _ := Iff.rfl
  expressible language encodes facts := ∃ (sentence : Sentence), sentence ∈ language ∧
    facts ⊆ encodes sentence ∧ encodes sentence ⊆ facts
  expressible_iff _ _ _ := Iff.rfl

end Cslib.Visualization
