/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Configuration

@[expose] public section

namespace WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted

set_option autoImplicit false

class AffinePlane (A LA : Type*) [Membership A LA] : Prop where
  line_unique : ∀ P Q : A, P ≠ Q → ∃! ℓ : LA, P ∈ ℓ ∧ Q ∈ ℓ
  playfair : ∀ (ℓ : LA) (P : A), P ∉ ℓ → ∃! ℓ' : LA, P ∈ ℓ' ∧ ∀ Q : A, Q ∈ ℓ → Q ∈ ℓ' → False
  exists_noncollinear :
    ∃ P Q R : A, P ≠ Q ∧ Q ≠ R ∧ P ≠ R ∧ ∀ ℓ : LA, P ∈ ℓ → Q ∈ ℓ → R ∈ ℓ → False

def AffineParallel (A LA : Type*) [Membership A LA] (ℓ₁ ℓ₂ : LA) : Prop :=
  ℓ₁ = ℓ₂ ∨ ∀ Q : A, Q ∈ ℓ₁ → Q ∈ ℓ₂ → False

def IsParallelClass (A LA : Type*) [Membership A LA] (S : Set LA) : Prop :=
  ∃ ℓ : LA, S = {ℓ' : LA | AffineParallel A LA ℓ ℓ'}

abbrev CompletionPoint (A LA : Type*) [Membership A LA] :=
  A ⊕ { S : Set LA // IsParallelClass A LA S }

abbrev CompletionLine (LA : Type*) :=
  Option LA

instance CompletionMembership (A LA : Type*) [Membership A LA] :
    Membership (CompletionPoint A LA) (CompletionLine LA) where
  mem := fun l p =>
    match p, l with
    | Sum.inl _, none => False
    | Sum.inr _, none => True
    | Sum.inl P, some ℓ => P ∈ ℓ
    | Sum.inr S, some ℓ => ℓ ∈ S.val

abbrev DeletedPoint (P' L' : Type*) [Membership P' L'] (m : L') :=
  { P : P' // P ∉ m }

abbrev DeletedLine (L' : Type*) (m : L') :=
  { ℓ : L' // ℓ ≠ m }

instance DeletedMembership (P' L' : Type*) [Membership P' L'] (m : L') :
    Membership (DeletedPoint P' L' m) (DeletedLine L' m) where
  mem := fun l p => p.val ∈ l.val

/-- **Projective completion of an affine plane.** Let `(A, L_A)` be an affine plane: two
distinct points lie on a unique line, through each point off a line passes a unique disjoint
(parallel) line, and three non-collinear points exist. Parallelism (equality or disjointness)
is an equivalence relation on `L_A`. Adjoining one point at infinity per parallel class,
together with the line at infinity `ℓ_∞`, yields points `P = A ⊔ L_∞` and lines `ℓ_∞`
plus `ℓ̄ = ℓ ∪ {[ℓ]}`; `(P, L, ∈)` is a synthetic projective plane. Conversely, deleting
any line `m` and its points from a synthetic projective plane yields an affine plane whose
projective completion is canonically isomorphic to the original plane: the line at infinity
maps to `m`, closures map to their lines, affine points map to themselves, and incidence is
preserved.

Sources: R. Hartshorne, _Foundations of Projective Geometry_, W. A. Benjamin, 1967,
Ch. 1, §1, Propositions 1.2–1.3, pp. 6–10; H. S. M. Coxeter, _Projective Geometry_,
2nd ed., Springer, 1987, Ch. 2, §2.1, <https://doi.org/10.1007/978-1-4612-6385-2>. -/
public theorem_wanted projective_completion_of_affine_plane :
    (∀ (A LA : Type*) [Membership A LA] [AffinePlane A LA],
      Equivalence (AffineParallel A LA) ∧
        Nonempty (Configuration.ProjectivePlane (CompletionPoint A LA) (CompletionLine LA))) ∧
      ∀ (P' L' : Type*) [Membership P' L'] [Configuration.ProjectivePlane P' L'] (m : L'),
        AffinePlane (DeletedPoint P' L' m) (DeletedLine L' m) ∧
          ∃ (eP : CompletionPoint (DeletedPoint P' L' m) (DeletedLine L' m) ≃ P')
            (eL : CompletionLine (DeletedLine L' m) ≃ L'),
            eL none = m ∧
              (∀ ℓ : DeletedLine L' m, eL (some ℓ) = ℓ.val) ∧
                (∀ P : DeletedPoint P' L' m, eP (Sum.inl P) = P.val) ∧
                  ∀ (p : CompletionPoint (DeletedPoint P' L' m) (DeletedLine L' m))
                    (l : CompletionLine (DeletedLine L' m)),
                    (p ∈ l) ↔ (eP p ∈ eL l)

end WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted
