/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitRowLifting
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntMainRowSplitting

/-!
# Relative lifting from the actual integer CE rows

The recorded CE projective terms and homology resolution supply the source
projectivity. The actual row splitting through the arbitrary-shape constructor
then lifts maps through term and cycle epimorphisms. The original row object,
resolution degree, target map and factorization equation remain literal.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C] {A : ChainComplex C ℤ}
  (Q : CartanEilenbergResolutionInt A) (q : ℕ) {L M : ChainComplex C ℤ}
  (f : L ⟶ M) [∀ p : ℤ, Epi (f.f p)] [∀ p : ℤ, Epi (cyclesMap f p)]
  (a : Q.bicomplex.flip.X (q : ℤ) ⟶ M)

/-- The actual CE row map lifts using its recorded projectivity and the
earned arbitrary-shape row splitting. -/
def liftRowMap : Q.bicomplex.flip.X (q : ℤ) ⟶ L := by
  letI : ∀ p : ℤ, Projective ((Q.bicomplex.flip.X (q : ℤ)).X p) :=
    fun p => Q.projective p (q : ℤ)
  letI : ∀ p : ℤ, Projective ((Q.bicomplex.flip.X (q : ℤ)).homology p) :=
    Q.rowHomology_projective_main q
  exact (Q.rowMainSplitting (q : ℤ)).liftMap f a

/-- The lift factors the SAME original row map through the SAME given
term-and-cycle epimorphism. -/
@[reassoc]
theorem liftRowMap_comp : Q.liftRowMap q f a ≫ f = a := by
  letI : ∀ p : ℤ, Projective ((Q.bicomplex.flip.X (q : ℤ)).X p) :=
    fun p => Q.projective p (q : ℤ)
  letI : ∀ p : ℤ, Projective ((Q.bicomplex.flip.X (q : ℤ)).homology p) :=
    Q.rowHomology_projective_main q
  change (Q.rowMainSplitting (q : ℤ)).liftMap f a ≫ f = a
  exact (Q.rowMainSplitting (q : ℤ)).liftMap_comp f a

end CategoryTheory.CartanEilenbergResolutionInt
