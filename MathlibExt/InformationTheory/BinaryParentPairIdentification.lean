/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Identifying two unlabelled binary codewords

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Vadhan defines coordinate
disagreement and asks about linear-code minimum weight. The equivalence of intersecting supports
with the absence of a third coordinatewise descendant (`descendants`) is Proposition 3(1) of
H. G. Schaathun and T. Helleseth, *Separating and Intersecting Properties of BCH and Kasami
Codes* (2003), §3 (not read; unverified), in its (2,1)-separating form. The unordered-parent
identification model is set up here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BinaryParentPairIdentification
variable {I : Type*}

/-- **Coordinatewise descendant.** A candidate word is compatible with two parents if each
of its symbols appears at that site in one of them. This local observation forgets which
parent contributed a symbol; no metric radius or stochastic channel is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Vadhan compares words
coordinate by coordinate for Hamming distance. For the pair $\{a,b\}$ this predicate says that
$u$ lies in the feasible set of H. G. Schaathun and T. Helleseth, *Separating and Intersecting
Properties of BCH and Kasami Codes* (2003), §1, p. 2 (not read; unverified). -/
def Desc {A : Type*} (a b u : I → A) := ∀ i, u i = a i ∨ u i = b i

/-- **Two-parent observation.** At each coordinate the two candidate parents must give the
same two symbols, up to swapping at that coordinate. Global interchange does not matter;
independent local swaps can in principle disguise a genuinely different pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. The source's usual observation
is one word. This unordered pair observation model is local. -/
def Same {A : Type*} (a b u v : I → A) := ∀ i,
  (u i = a i ∧ v i = b i) ∨ (u i = b i ∧ v i = a i)

/-- **Intersecting binary code.** Every two nonzero codewords have a coordinate where they
are both nonzero. The alphabet is the two-element field; a finite block length is not needed
for this support property.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Problem 5.4(2) asks about
minimum weight, not mutual intersection of all nonzero supports. This predicate is local. -/
def Intersecting (C : Submodule (ZMod 2) (I → ZMod 2)) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ 0 → y ≠ 0 → ∃ i, x i ≠ 0 ∧ y i ≠ 0

/-- **A descendant always completes to a competing pair.** In a linear code over the
binary field, if a third word fits the local observations from two parents, their sum with
the third word is its partner. The arithmetic completion preserves every unordered symbol
pair, not just the coordinatewise union of supports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. The source asks about binary
and other linear codes. The completion construction is derived here. -/
theorem completePair {C : Submodule (ZMod 2) (I → ZMod 2)} {a b u : I → ZMod 2}
    (ha : a ∈ C) (hb : b ∈ C) (hu : u ∈ C) (d : Desc a b u) :
    a+b+u ∈ C ∧ Same a b u (a+b+u) := by
  refine ⟨C.add_mem (C.add_mem ha hb) hu,?_⟩; intro i; rcases d i with e|e
  · left; refine ⟨e,?_⟩; simp only [Pi.add_apply,e]
    have := CharTwo.add_self_eq_zero (a i); linear_combination this
  · right; refine ⟨e,?_⟩; simp only [Pi.add_apply,e]
    have := CharTwo.add_self_eq_zero (b i); linear_combination this

/-- **No third compatible parent iff supports intersect.** For a linear code `C` over the
binary field, indexed by an arbitrary type `I`, every two nonzero codewords have a common
nonzero coordinate if and only if, whenever codewords `a`, `b` and `u` satisfy `Desc a b u`,
`u = a` or `u = b`. Neither a dimension hypothesis nor a minimum-distance estimate is needed.

Sources: H. G. Schaathun and T. Helleseth, *Separating and Intersecting Properties of BCH and
Kasami Codes* (2003), §3, Proposition 3(1) (not read; unverified): a binary linear code is
2-wise intersecting if and only if it is (2,1)-separating. Adaptations here: `Desc a b u` is the
negation of the (2,1)-separation condition for `u` and the pair `a`, `b` (the case `a = b` is
trivial), and the index type is arbitrary instead of a finite block length. Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161, gives the linear-code setting.
-/
theorem descendants (C : Submodule (ZMod 2) (I → ZMod 2)) :
    Intersecting C ↔ ∀ a ∈ C, ∀ b ∈ C, ∀ u ∈ C, Desc a b u → u=a ∨ u=b := by
  constructor
  · intro h a ha b hb u hu d; by_contra! ne
    obtain ⟨i,h1,h2⟩ := h (u-a) (C.sub_mem hu ha) (u-b) (C.sub_mem hu hb)
      (sub_ne_zero.mpr ne.1) (sub_ne_zero.mpr ne.2)
    rcases d i with e|e <;> simp [Pi.sub_apply,e] at *
  · intro h x hx y hy nx ny; by_contra! disj
    -- A disjoint pair of nonzero words `x`, `y`: `x` is a descendant of `0` and `x + y`.
    have d : Desc 0 (x+y) x := by
      intro i; by_cases e : x i=0
      · exact Or.inl e
      · exact Or.inr (by simp [disj i e])
    rcases h 0 C.zero_mem _ (C.add_mem hx hy) _ hx d with e|e
    · exact nx e
    · exact ny (add_left_cancel (show x+0=x+y by simpa using e)).symm

/-- **Exact identification of an unordered pair.** A linear code over the binary field
always recovers its two parents up to one global swap from the unordered symbols at every
coordinate exactly when its nonzero supports intersect pairwise. Repeated parents and the
zero word are included. This is an identifiability theorem, not an efficient decoder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. The ordinary Hamming and
linear-code definitions are the source context. This two-word observation criterion is derived
here. -/
theorem identify (C : Submodule (ZMod 2) (I → ZMod 2)) :
    Intersecting C ↔ ∀ a ∈ C, ∀ b ∈ C, ∀ u ∈ C, ∀ v ∈ C,
      Same a b u v → (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  constructor
  · intro h a ha b hb u hu v _ obs
    have d : Desc a b u := fun i ↦ (obs i).imp And.left And.left
    rcases (descendants C).mp h a ha b hb u hu d with rfl|rfl
    · left; refine ⟨rfl,?_⟩; funext i; rcases obs i with e|e <;> grind
    · right; refine ⟨rfl,?_⟩; funext i; rcases obs i with e|e <;> grind
  · intro h; apply (descendants C).mpr; intro a ha b hb u hu d
    obtain ⟨hc,obs⟩ := completePair ha hb hu d
    exact (h a ha b hb u hu _ hc obs).imp And.left And.left

end MathlibExt.InformationTheory.BinaryParentPairIdentification
