/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.Order

/-!
# Subshifts of finite type, sofic and effective subshifts

Finite alphabets are represented by `Fin n`, including the empty alphabet.
Mathlib patterns are padded with `none`; on their support they contain only
letters `some a`. A finite pattern is encoded by a list of coordinate/letter
pairs with distinct coordinates. Recognizability is required of the set of all
such encodings of the forbidden family, using the standard `Primcodable`
instances for integers, finite tuples, finite alphabets and lists.
-/

@[expose] public section

namespace Cslib.SubshiftClassesWanted

open SymbolicDynamics.FullShift

/-- The lattice of positions in dimension `d`. -/
abbrev Position (d : ℕ) := Fin d → ℤ

/-- Configurations over an alphabet with `n` letters. -/
abbrev Configuration (n d : ℕ) := Position d → Fin n

/-- A Mathlib finite pattern whose supported values are alphabet letters. -/
abbrev FinitePattern (n d : ℕ) :=
  {p : Pattern (Option (Fin n)) (Position d) //
    ∀ i ∈ p.support, ∃ a : Fin n, p.config i = some a}

/-- Finite lists of positions and letters, with the standard primitive recursive encoding. -/
abbrev PatternCode (n d : ℕ) := List (Position d × Fin n)

/-- A code lists precisely the supported cells of a pattern, each coordinate once. -/
def CodeRepresents {n d : ℕ} (c : PatternCode n d) (p : FinitePattern n d) : Prop :=
  (c.map Prod.fst).Nodup ∧
    ∀ (i : Position d) (a : Fin n),
      (i, a) ∈ c ↔ i ∈ p.val.support ∧ p.val.config i = some a

/-- Configurations avoiding every translate of every pattern in `F`. -/
def avoiding {n d : ℕ} (F : Set (FinitePattern n d)) : Set (Configuration n d) :=
  (fun x i => some (x i)) ⁻¹' forbidden (Subtype.val '' F)

/-- A subshift is of finite type when a finite forbidden family presents it. -/
def IsFiniteType {n d : ℕ} (Y : Set (Configuration n d)) : Prop :=
  ∃ F : Set (FinitePattern n d), F.Finite ∧ Y = avoiding F

/-- A sofic subshift is the cellwise letter-map image of an SFT over a finite alphabet. -/
def IsSofic {n d : ℕ} (Y : Set (Configuration n d)) : Prop :=
  ∃ (m : ℕ) (X : Set (Configuration m d)) (π : Fin m → Fin n),
    IsFiniteType X ∧ Y = (fun x i => π (x i)) '' X

/-- An effective subshift has a forbidden family with machine-recognizable finite codes. -/
def IsEffective {n d : ℕ} (Y : Set (Configuration n d)) : Prop :=
  ∃ F : Set (FinitePattern n d), Y = avoiding F ∧
    Cslib.Decidability.TM2Recognizable
      (fun c : PatternCode n d => ∃ p ∈ F, CodeRepresents c p)

/-- Subshifts are exactly forbidden-pattern avoidance sets, equivalently closed,
shift-invariant subsets of the product of discrete alphabets. Finite type means
having a finite forbidden family; sofic means being a letter-map image of an SFT;
effective means having a recursively enumerable forbidden family, expressed here
by multi-stack recognizability of its finite-pattern codes. Every SFT is sofic and
every sofic subshift is effective. A vector is broken at a position when the
translated letter differs there; strong aperiodicity means every nonzero vector
is broken somewhere, equivalently no nonzero shift fixes the configuration.

The dimension is positive. The alphabet and the subshift may be empty.
The source's shift `σᵗ(x)ᵢ = xᵢ₋ₜ` is Mathlib's `shift (-t)`.

Source: A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in
Higher Dimension", STACS 2022, LIPIcs 219, Article 19,
https://doi.org/10.4230/LIPIcs.STACS.2022.19;
arXiv:2202.07377v1, Definitions 1–3 and Section 1. The aperiodicity quantifier
excludes zero, as specified in Section 1. -/
theorem_wanted subshift_classes_wanted (n d : ℕ) (hd : 1 ≤ d) :
    (∀ (F : Set (FinitePattern n d)) (x : Configuration n d),
      x ∈ avoiding F ↔
        ∀ w ∈ F, ¬∃ t : Position d,
          ∀ j ∈ w.val.support, some (x (t + j)) = w.val.config j) ∧
    (∀ Y : Set (Configuration n d),
      (∃ F : Set (FinitePattern n d), Y = avoiding F) ↔
        ∃ X : Subshift (Fin n) (Position d), X.carrier = Y) ∧
    (∀ Y : Set (Configuration n d),
      (∃ X : Subshift (Fin n) (Position d), X.carrier = Y) ↔
        IsClosed Y ∧ ∀ t : Position d, Set.MapsTo (shift (-t)) Y Y) ∧
    (∀ Y : Set (Configuration n d), IsFiniteType Y → IsSofic Y) ∧
    (∀ Y : Set (Configuration n d), IsSofic Y → IsEffective Y) ∧
    (∀ x : Configuration n d,
      (∀ p : Position d, p ≠ 0 → ∃ i : Position d, x (i + p) ≠ x i) ↔
        ∀ p : Position d, p ≠ 0 → shift (-p) x ≠ x)

end Cslib.SubshiftClassesWanted
