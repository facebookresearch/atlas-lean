/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Local native homology preservation for zero differentials

An arbitrary zero-morphism-preserving functor carries the native zero-differential
left and right homology data to homology data. The relevant kernel and cokernel
are the native zero-arrow diagrams. This proves the local preservation classes
without any finite-limit or finite-colimit preservation assumption.

Source: native LeftHomologyData.ofZeros, RightHomologyData.ofZeros, and the
native preservation instances for the kernel and cokernel of a zero arrow.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

/-- **Zero differentials earn native left homology preservation.**

Let C : Type uC and D : Type uD be categories with morphism universes vC,vD
and zero morphisms. For F : C ⥤ D preserving zero morphisms and
S : ShortComplex C with S.f = 0 and S.g = 0,
\[
 F.\mathrm{PreservesLeftHomologyOf}(S).
\]
The proof preserves the explicit native data with cycles and homology S.X₂;
it then uses the native mk' transport to all left homology data.

Source: native zero-arrow kernel/cokernel preservation and left ofZeros data. -/
lemma preservesLeftHomologyOf_zeroDifferentials
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (S : ShortComplex C)
    (hf : S.f = 0) (hg : S.g = 0) : F.PreservesLeftHomologyOf S := by
  let h := ShortComplex.LeftHomologyData.ofZeros S hf hg
  letI : h.IsPreservedBy F :=
    { g := by rw [hg]; infer_instance
      f' := by
        change PreservesColimit
          (parallelPair (ShortComplex.LeftHomologyData.ofZeros S hf hg).f' 0) F
        rw [ShortComplex.LeftHomologyData.ofZeros_f']
        infer_instance }
  exact PreservesLeftHomologyOf.mk' (F := F) (S := S) h

/-- **Zero differentials earn native right homology preservation.**

For categories C : Type uC and D : Type uD, with morphism universes vC,vD
and zero morphisms, let F : C ⥤ D preserve zero morphisms and
S : ShortComplex C satisfy S.f = 0 and S.g = 0. Then
\[
 F.\mathrm{PreservesRightHomologyOf}(S).
\]
The explicit native right data have opcycles and homology S.X₂. The conclusion
is a local native preservation class, with no general exactness claim.

Source: native zero-arrow kernel/cokernel preservation and right ofZeros data. -/
lemma preservesRightHomologyOf_zeroDifferentials
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (S : ShortComplex C)
    (hf : S.f = 0) (hg : S.g = 0) : F.PreservesRightHomologyOf S := by
  let h := ShortComplex.RightHomologyData.ofZeros S hf hg
  letI : h.IsPreservedBy F :=
    { f := by rw [hf]; infer_instance
      g' := by
        change PreservesLimit
          (parallelPair (ShortComplex.RightHomologyData.ofZeros S hf hg).g' 0) F
        rw [ShortComplex.RightHomologyData.ofZeros_g']
        infer_instance }
  exact PreservesRightHomologyOf.mk' (F := F) (S := S) h

end CategoryTheory.Functor
