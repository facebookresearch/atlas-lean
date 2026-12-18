/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.Additive

/-!
# Actual degreewise split sequences under additive coefficients

Let \(S\) be a short complex of native shape-\(c\) complexes in abelian
\(C\). An actual native splitting of its evaluated short complex in every
degree earns the original short exact sequence. It need not give a splitting
by maps of complexes, so its native connecting maps may be nonzero.

For additive \(F:C\to D\) between abelian categories, map each original
degree splitting. Native degreewise exactness then earns short exactness of
the actual mapped sequence. No global exactness of \(F\), preserved sequence
certificate, or proposed connecting comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {S : ShortComplex (HomologicalComplex C c)}

/-- **Actual degreewise source splittings earn the original short exact sequence.**
For abelian \(C\), arbitrary shape \(c\), original \(S\), and native
splittings \(t_i\) of \(S\)'s evaluated sequences, the actual sequence
\(S\) is short exact in the native category of complexes.

Source: derived here. -/
theorem degreewiseSplitShortExact
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting) : S.ShortExact :=
  shortExact_of_degreewise_shortExact S (fun i => (t i).shortExact)

/-- **Additive coefficients map the actual degreewise splitting data.**
For abelian \(C,D\), original \(S,c,t_i\), additive \(F:C\to D\), and
degree \(i\), the actual evaluated mapped sequence has the native mapped
splitting of \(t_i\). Its maps are \(F\) of the original degree maps.

Source: derived here. -/
def mappedDegreewiseSequenceSplitting
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting)
    (F : C ⥤ D) [F.Additive] (i : I) :
    ((S.map (F.mapHomologicalComplex c)).map (HomologicalComplex.eval D c i)).Splitting :=
  (t i).map F

/-- **Additive coefficients earn the actual mapped short exact sequence.**
For original degreewise native splittings \(t_i\) of \(S\) and additive
\(F:C\to D\), the actual mapped complex sequence is short exact. The
source condition is degreewise splitting, not a splitting by complex maps.

Source: derived here. -/
theorem mappedDegreewiseSplitShortExact
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting)
    (F : C ⥤ D) [F.Additive] : (S.map (F.mapHomologicalComplex c)).ShortExact :=
  shortExact_of_degreewise_shortExact _
    (fun i => (mappedDegreewiseSequenceSplitting t F i).shortExact)

end HomologicalComplex
