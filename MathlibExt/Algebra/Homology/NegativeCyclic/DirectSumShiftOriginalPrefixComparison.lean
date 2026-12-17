/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftCompletionCutoffs

/-!
# Actual original mixed prefix and literal window cochain comparison

For the original direct-sum shift graded mixed complex, the prefix of
length $N+1$ retains lower columns $0,\ldots,N$ and positive upper
columns $1,\ldots,N$. The native finite product chart identifies its
actual degree terms with those of the literal length-$N$ window.

The original prefix projection intertwines these charts with the actual
completion-to-window cutoff. Its degreewise epimorphism then proves
differential compatibility, using the already-earned original
mixed-completion cochain isomorphism. Native component construction gives
the actual prefix/window isomorphism and the same successor cutoff square.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual original mixed-product projection to a fixed prefix.**

The map $p_L$ is the leg at original stage $L$ of the published limiting
prefix cone for the same original graded mixed weights. It retains
columns $0,\ldots,L-1$ with their native quotient differential.

Source: derived here. -/
def directSumShiftOriginalPrefixProjection (L : ℕ) :
    negativeCyclicComplex (directSumShiftGradedMixed k) 0 ⟶
      directSumShiftOriginalPrefix k L :=
  (negativePrefixCone (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k) 0
    (directSumShiftWeightEpsilon_closed k) (directSumShiftWeightEpsilon_square k)).π.app (op L)

/-- **Original degreewise projection square for the finite term charts.**

For prefix length $N+1$, the original projection followed by the finite
term chart equals the earned mixed-completion chart followed by the
literal length-$N$ cutoff, in every total degree.

Source: derived here. -/
theorem directSumShiftOriginalPrefixProjection_term (N : ℕ) (n : ℤ) :
    (directSumShiftOriginalPrefixProjection k (N + 1)).f n ≫
        (directSumShiftOriginalPrefixTermIso k N n).hom =
      (directSumShiftOriginalNegativeCyclicCompletionIso k).hom.f n ≫
        (directSumShiftCompletionCut k N).f n := by
  have hrow : ∀ (x : (negativeCyclicComplex (directSumShiftGradedMixed k) 0).X n)
      (i : Fin (N + 1)),
      (ModuleCat.piIsoPi
        (fun j : Fin (N + 1) => (directSumShiftWeightComplex k (j.val : ℤ)).X
          (n - 2 * (j.val : ℤ)))).hom
          ((directSumShiftOriginalPrefixProjection k (N + 1)).f n x) i =
        (negativeCyclicTermIso (directSumShiftGradedMixed k) 0 n).hom x i.val := by
    intro x i
    have hπ := congrArg (fun f => f x)
      (HomologicalComplex.countableProductPrefixProjection_f
        (weightedProductComplex (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k)
          (directSumShiftWeightEpsilon_closed k) (directSumShiftWeightEpsilon_square k) 0)
        (weightedFamily (directSumShiftWeightComplex k) 0)
        (negativeCyclicPrefixChart (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k) 0
          (directSumShiftWeightEpsilon_closed k) (directSumShiftWeightEpsilon_square k))
        (negativePrefixInternal (directSumShiftWeightComplex k) 0)
        (negativePrefixEntry (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k) 0)
        (negativeCyclicPrefixRow_chart (directSumShiftWeightComplex k)
          (directSumShiftWeightEpsilon k) 0 (directSumShiftWeightEpsilon_closed k)
          (directSumShiftWeightEpsilon_square k)) (N + 1) n)
    simpa [directSumShiftOriginalPrefixProjection, negativeCyclicTermIso,
      negativeCyclicPrefixChart, ModuleCat.piIsoPi_hom_ker_subtype,
      Pi.finitePrefixProjection, Pi.map'_comp_π] using congrArg
        (fun z => (ModuleCat.piIsoPi
          (fun j : Fin (N + 1) => (directSumShiftWeightComplex k (j.val : ℤ)).X
            (n - 2 * (j.val : ℤ)))).hom z i) hπ
  ext x
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · change (if n = -1 then
        ((ModuleCat.piIsoPi
          (fun j : Fin (N + 1) => (directSumShiftWeightComplex k (j.val : ℤ)).X
            (n - 2 * (j.val : ℤ)))).hom
              ((directSumShiftOriginalPrefixProjection k (N + 1)).f n x) i).val else 0) = _
    rw [hrow]
    rfl
  · change (if n = 0 then
        ((ModuleCat.piIsoPi
          (fun j : Fin (N + 1) => (directSumShiftWeightComplex k (j.val : ℤ)).X
            (n - 2 * (j.val : ℤ)))).hom
              ((directSumShiftOriginalPrefixProjection k (N + 1)).f n x) i.succ).val else 0) = _
    rw [hrow]
    rfl

/-- **Actual differential compatibility of original prefix and finite window.**

The original finite term chart intertwines native differentials. The
proof precomposes with the original degreewise prefix epimorphism and
uses its actual projection square, both original cochain commutativities,
and the earned mixed-completion isomorphism.

Source: derived here. -/
theorem directSumShiftOriginalPrefixTermIso_comm (N : ℕ) (n m : ℤ)
    (h : (ComplexShape.up ℤ).Rel n m) :
    (directSumShiftOriginalPrefixTermIso k N n).hom ≫
        (directSumShiftWindowComplex k N).d n m =
      (directSumShiftOriginalPrefix k (N + 1)).d n m ≫
        (directSumShiftOriginalPrefixTermIso k N m).hom := by
  haveI : Epi ((directSumShiftOriginalPrefixProjection k (N + 1)).f n) := by
    dsimp [directSumShiftOriginalPrefixProjection]
    infer_instance
  apply (cancel_epi ((directSumShiftOriginalPrefixProjection k (N + 1)).f n)).1
  rw [← Category.assoc, directSumShiftOriginalPrefixProjection_term]
  rw [Category.assoc, (directSumShiftCompletionCut k N).comm n m]
  rw [← Category.assoc, (directSumShiftOriginalNegativeCyclicCompletionIso k).hom.comm n m]
  rw [Category.assoc, ← directSumShiftOriginalPrefixProjection_term]
  rw [← Category.assoc, (directSumShiftOriginalPrefixProjection k (N + 1)).comm n m]

/-- **Earned actual original-prefix and literal-window cochain isomorphism.**

The original negative-cyclic prefix of length $N+1$ is isomorphic to
the literal finite window of length $N$. The actual component charts and
differential square determine this native isomorphism, preserving the
original lower and positive upper coordinates.

Source: derived here. -/
def directSumShiftOriginalPrefixWindowIso (N : ℕ) :
    directSumShiftOriginalPrefix k (N + 1) ≅ directSumShiftWindowComplex k N :=
  HomologicalComplex.Hom.isoOfComponents (directSumShiftOriginalPrefixTermIso k N)
    (directSumShiftOriginalPrefixTermIso_comm k N)

/-- **Actual cochain projection square for original prefix and completion.**

The original prefix projection followed by the earned prefix/window
isomorphism is the earned mixed-completion isomorphism followed by the
literal finite cutoff. This is the equality of the same original maps.

Source: derived here. -/
theorem directSumShiftOriginalPrefixProjection_window (N : ℕ) :
    directSumShiftOriginalPrefixProjection k (N + 1) ≫
        (directSumShiftOriginalPrefixWindowIso k N).hom =
      (directSumShiftOriginalNegativeCyclicCompletionIso k).hom ≫
        directSumShiftCompletionCut k N := by
  ext n
  exact directSumShiftOriginalPrefixProjection_term k N n

/-- **Actual original successor restriction between fixed prefixes.**

The map $P_{N+2}\to P_{N+1}$ is the published original successor
bond, retaining the first $N+1$ weighted columns and their quotient
differential.

Source: derived here. -/
def directSumShiftOriginalPrefixDrop (N : ℕ) :
    directSumShiftOriginalPrefix k (N + 2) ⟶ directSumShiftOriginalPrefix k (N + 1) :=
  (negativePrefixFunctor (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k) 0
    (directSumShiftWeightEpsilon_closed k) (directSumShiftWeightEpsilon_square k)).map
      (homOfLE (Nat.le_succ (N + 1))).op

/-- **Original successor projection identity.**

The original projection to $P_{N+2}$ followed by its actual restriction
is the original projection to $P_{N+1}$. This is the native naturality
of the same original prefix cone.

Source: derived here. -/
theorem directSumShiftOriginalPrefixProjection_drop (N : ℕ) :
    directSumShiftOriginalPrefixProjection k (N + 2) ≫
        directSumShiftOriginalPrefixDrop k N =
      directSumShiftOriginalPrefixProjection k (N + 1) := by
  simpa only [Functor.const_obj_map, Category.id_comp] using
    ((negativePrefixCone (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k) 0
      (directSumShiftWeightEpsilon_closed k) (directSumShiftWeightEpsilon_square k)).π.naturality
      (homOfLE (Nat.le_succ (N + 1))).op).symm

/-- **Actual original-prefix and literal-window successor cutoff square.**

The earned prefix/window isomorphisms commute with the original prefix
restriction and the literal window drop. The square is determined after
precomposition with the same original prefix projection.

Source: derived here. -/
theorem directSumShiftOriginalPrefixWindowIso_drop (N : ℕ) :
    directSumShiftOriginalPrefixDrop k N ≫ (directSumShiftOriginalPrefixWindowIso k N).hom =
      (directSumShiftOriginalPrefixWindowIso k (N + 1)).hom ≫
        directSumShiftWindowDrop k N := by
  haveI : Epi (directSumShiftOriginalPrefixProjection k (N + 2)) := by
    dsimp [directSumShiftOriginalPrefixProjection]
    infer_instance
  apply (cancel_epi (directSumShiftOriginalPrefixProjection k (N + 2))).1
  rw [← Category.assoc, directSumShiftOriginalPrefixProjection_drop,
    directSumShiftOriginalPrefixProjection_window, ← Category.assoc,
    directSumShiftOriginalPrefixProjection_window, Category.assoc,
    directSumShiftCompletionCut_drop]

/-- **Native vanishing of positive-length original-prefix degree-zero homology.**

For every $N$, the actual original prefix $P_{N+1}$ has zero native
$H^0$, because its earned native cochain isomorphism transports the
proved literal finite-window vanishing. No finite-homology comparison is
an assumption.

Source: derived here. -/
theorem directSumShiftOriginalPrefix_homologyZero (N : ℕ) :
    IsZero ((directSumShiftOriginalPrefix k (N + 1)).homology 0) := by
  let e := HomologicalComplex.homologyMapIso (directSumShiftOriginalPrefixWindowIso k N) 0
  exact (directSumShiftWindowHomologyZero_isZero k N).of_iso e

/-- **Actual zero object at empty original-prefix length.**

The original prefix $P_0$ has an empty categorical product in every
degree. Its identity is zero by finite-product extensionality, so the
native cochain complex is zero.

Source: derived here. -/
theorem directSumShiftOriginalPrefix_zero_isZero :
    IsZero (directSumShiftOriginalPrefix k 0) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext n
  apply Pi.hom_ext
  intro i
  exact Fin.elim0 i

/-- **Native degree-zero homology vanishes at every original-prefix length.**

For positive lengths this is the earned original-prefix/window comparison;
for the empty length it follows from the actual zero complex. The
statement retains the original stage-zero convention.

Source: derived here. -/
theorem directSumShiftOriginalPrefix_all_homologyZero (L : ℕ) :
    IsZero ((directSumShiftOriginalPrefix k L).homology 0) := by
  cases L with
  | zero =>
      exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).map_isZero
        (directSumShiftOriginalPrefix_zero_isZero k)
  | succ N => exact directSumShiftOriginalPrefix_homologyZero k N

end CochainComplex.NegativeCyclic
