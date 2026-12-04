/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Manifold

/-!
# Free C∞-rings on finitely many generators

The free C∞-ring on `n` generators is the ring of all smooth functions `ℝⁿ → ℝ`.
Evaluation on a tuple in a C∞-ring extends uniquely to an operation-preserving
homomorphism. The homomorphism-to-tuple equivalence is natural in the target.
Zero generators give the initial real C∞-ring, including its literal constant and
evaluation maps. Maps between free C∞-rings correspond contravariantly to smooth
maps between Cartesian spaces.

## References

* A. Kock, *Synthetic Differential Geometry*, second edition (2006), Proposition III.5.1.
* I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis* (1991), Proposition I.1.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry.CInfinityRing

open Smooth

universe u v

/-- The C∞-ring of all smooth functions `ℝⁿ → ℝ`, with operations given by
pointwise smooth composition, for every finite `n`, including zero. -/
abbrev free (n : ℕ) : CInfinityRing.{0} :=
  smoothFunctions 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))

/-- The `i`-th distinguished generator of the free C∞-ring on `n` generators
is the smooth coordinate function `x ↦ x i`. -/
def freeCoordinate (n : ℕ) (i : Fin n) : free n := SmoothOperation.proj n i

/-- Evaluation of a smooth operation in a free C∞-ring is substitution of the
smooth functions supplied as its inputs. -/
@[simp]
lemma free_eval {n m : ℕ} (f : SmoothOperation n) (g : Fin n → free m) :
    (free m).eval f g = f.subst g := rfl

/-- The extension of a tuple `a : Fin n → R` to the homomorphism from `C∞(ℝⁿ)`
that takes a smooth function `f` to its interpretation `R.eval f a`. -/
def freeLift (R : CInfinityRing.{u}) {n : ℕ} (a : Fin n → R) : Hom (free n) R where
  toFun f := R.eval f a
  map_eval f g := R.eval_subst f g a

/-- The extension associated to a tuple acts by interpretation of each smooth function. -/
@[simp]
lemma freeLift_apply (R : CInfinityRing.{u}) {n : ℕ} (a : Fin n → R) (f : free n) :
    freeLift R a f = R.eval f a := rfl

/-- The extension of a tuple sends each distinguished coordinate to the corresponding entry. -/
lemma freeLift_coordinate (R : CInfinityRing.{u}) {n : ℕ} (a : Fin n → R) (i : Fin n) :
    freeLift R a (freeCoordinate n i) = a i := R.eval_proj i a

/-- The free-object equivalence: a C∞-homomorphism from `C∞(ℝⁿ)` to any carrier-universe
C∞-ring `R` is determined by its values on the `n` coordinate functions. Its inverse
sends `a` to `f ↦ R.eval f a`, with both inverse identities. -/
def freeHomEquiv (R : CInfinityRing.{u}) (n : ℕ) : Hom (free n) R ≃ (Fin n → R) where
  toFun h i := h (freeCoordinate n i)
  invFun := freeLift R
  left_inv h := by
    apply Hom.ext
    intro f
    exact (h.map_eval (show SmoothOperation n from f)
      (fun i ↦ freeCoordinate n i)).symm.trans
        (congrArg h (SmoothOperation.subst_proj (show SmoothOperation n from f)))
  right_inv a := by
    funext i
    exact R.eval_proj i a

/-- The free-object equivalence evaluates a homomorphism on the distinguished coordinates. -/
@[simp]
lemma freeHomEquiv_apply (R : CInfinityRing.{u}) (n : ℕ) (h : Hom (free n) R) (i : Fin n) :
    freeHomEquiv R n h i = h (freeCoordinate n i) := rfl

/-- Two homomorphisms from the free C∞-ring that agree on its coordinates are equal. -/
lemma freeHom_ext {R : CInfinityRing.{u}} {n : ℕ} {h k : Hom (free n) R}
    (hhk : ∀ i, h (freeCoordinate n i) = k (freeCoordinate n i)) : h = k :=
  (freeHomEquiv R n).injective (funext hhk)

/-- The free-object equivalence is natural in the target C∞-ring: postcomposition
acts coordinatewise on the classified tuple. -/
lemma freeHomEquiv_natural {R : CInfinityRing.{u}} {S : CInfinityRing.{v}} {n : ℕ}
    (h : Hom R S) (k : Hom (free n) R) :
    freeHomEquiv S n (h.comp k) = fun i ↦ h (freeHomEquiv R n k i) := rfl

/-- Extending the image of a tuple under a C∞-homomorphism equals postcomposing its extension. -/
lemma freeLift_natural {R : CInfinityRing.{u}} {S : CInfinityRing.{v}} {n : ℕ}
    (h : Hom R S) (a : Fin n → R) :
    freeLift S (fun i ↦ h (a i)) = h.comp (freeLift R a) := by
  apply Hom.ext
  intro f
  exact (h.map_eval f a).symm

/-- There is exactly one homomorphism from the zero-generator free C∞-ring to
any C∞-ring, even when its carrier is in a different universe. -/
instance (R : CInfinityRing.{u}) : Unique (Hom (free 0) R) :=
  (freeHomEquiv R 0).unique

/-- The C∞-homomorphism from the real C∞-ring into `R`, given by interpretation
of the nullary real constants. -/
def fromReal (R : CInfinityRing.{u}) : Hom real R where
  toFun := R.scalar
  map_eval f a := by
    change R.scalar (f (WithLp.toLp 2 a)) = R.eval f (fun i ↦ R.scalar (a i))
    have hf : f.subst (fun i ↦ SmoothOperation.constant 0 (a i)) =
        SmoothOperation.constant 0 (f (WithLp.toLp 2 a)) := by
      ext x
      rfl
    calc
      R.scalar (f (WithLp.toLp 2 a)) =
          R.eval (f.subst (fun i ↦ SmoothOperation.constant 0 (a i))) Fin.elim0 :=
        congrArg (fun op : SmoothOperation 0 ↦ R.eval op Fin.elim0) hf.symm
      _ = R.eval f (fun i ↦ R.eval (SmoothOperation.constant 0 (a i)) Fin.elim0) :=
        R.eval_subst _ _ _
      _ = R.eval f (fun i ↦ R.scalar (a i)) := rfl

/-- A C∞-homomorphism from the real C∞-ring is uniquely the nullary-constant homomorphism. -/
lemma fromReal_unique (R : CInfinityRing.{u}) (h : Hom real R) : h = fromReal R := by
  apply Hom.ext
  intro r
  exact h.map_scalar r

/-- The ordinary real C∞-ring is initial in the category of small-carrier C∞-rings.
Its unique homomorphism to `R` is the nullary-constant interpretation. -/
def realIsInitial : IsInitial real :=
  IsInitial.ofUniqueHom fromReal (fun R h ↦ fromReal_unique R h)

/-- The zero-generator free C∞-ring is isomorphic to the real C∞-ring. The forward
map evaluates at the unique zero-dimensional point; the inverse forms constant functions. -/
def freeZeroIsoReal : free 0 ≅ real where
  hom := evaluation (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (0 : EuclideanSpace ℝ (Fin 0))
  inv := fromReal (free 0)
  hom_inv_id := by
    apply Hom.ext
    intro f
    apply ContMDiffMap.ext
    intro x
    exact congrArg f (Subsingleton.elim 0 x)
  inv_hom_id := by
    apply Hom.ext
    intro r
    rfl

/-- Homomorphisms `C∞(ℝⁿ) → C∞(ℝᵐ)` correspond to smooth maps `ℝᵐ → ℝⁿ`.
The forward map takes the tuple of coordinate images; the inverse is precomposition. -/
def freeHomEquivMap (n m : ℕ) : Hom (free n) (free m) ≃
    (CartesianSpace.mk m ⟶ CartesianSpace.mk n) where
  toFun h := SmoothOperation.tuple (fun i ↦ h (freeCoordinate n i))
  invFun f := pullback f
  left_inv h := by
    apply Hom.ext
    intro f
    exact (h.map_eval (show SmoothOperation n from f)
      (fun i ↦ freeCoordinate n i)).symm.trans
        (congrArg h (SmoothOperation.subst_proj (show SmoothOperation n from f)))
  right_inv f := by
    apply ContMDiffMap.ext
    intro x
    rfl

end SyntheticDifferentialGeometry.CInfinityRing
