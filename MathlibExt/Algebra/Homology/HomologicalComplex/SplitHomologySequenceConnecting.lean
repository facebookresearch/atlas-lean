/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceCoefficients
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# Actual connecting maps and finite split homology sequences

For an original native short exact sequence \(S\) of shape-\(c\) complexes,
the homology sequence at a degree is short exact precisely when the two
adjacent native connecting maps vanish. The middle homology pair is always
exact; the adjacent native pairs detect its monicity and epicity.

An actual source splitting of \(H_i(S)\) makes its right homology arrow
epic and therefore kills the outgoing connecting map. An actual splitting of
\(S\) as a sequence of complexes earns this in every degree. Additive
coefficients map that original splitting, so the native mapped connecting
maps also vanish, without a global exactness hypothesis on the coefficient functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {S : ShortComplex (HomologicalComplex C c)}

/-- **The actual finite homology sequence detects both native connecting maps.**
For abelian \(C\), arbitrary shape \(c\), original short exact \(h_S:S\),
and indices \(p,i,q\) with \(c(p,i)\), \(c(i,q)\), the actual \(H_i(S)\)
is short exact exactly when \(\delta_{p,i}=0\) and \(\delta_{i,q}=0\).
The conclusion is about the original native connecting morphisms.

Source: derived here. -/
theorem ordinaryHomologySequence_shortExact_iff_connecting_zero
    (hS : S.ShortExact) (p i q : I) (hpi : c.Rel p i) (hiq : c.Rel i q) :
    (ordinaryHomologySequence S i).ShortExact ↔
      hS.δ p i hpi = 0 ∧ hS.δ i q hiq = 0 := by
  constructor
  · intro h
    have hm : Mono (homologyMap S.f i) := h.mono_f
    have he : Epi (homologyMap S.g i) := h.epi_g
    exact ⟨(hS.homology_exact₁ p i hpi).mono_g_iff.mp hm,
      (hS.homology_exact₃ i q hiq).epi_f_iff.mp he⟩
  · rintro ⟨hleft, hright⟩
    exact
      { exact := hS.homology_exact₂ i
        mono_f := (hS.homology_exact₁ p i hpi).mono_g_iff.mpr hleft
        epi_g := (hS.homology_exact₃ i q hiq).epi_f_iff.mpr hright }

/-- **The actual original homology splitting kills its outgoing connecting map.**
For an original short exact \(S\) of shape-\(c\) complexes in abelian \(C\),
degree \(i\), native splitting \(h\) of \(H_i(S)\), and \(c(i,j)\),
the original \(\delta_{i,j}\) vanishes because the actual homology right map is epic.

Source: derived here. -/
theorem ordinaryHomologySequenceSplitting_connecting_zero
    (hS : S.ShortExact) (i j : I) (hij : c.Rel i j)
    (h : (ordinaryHomologySequence S i).Splitting) : hS.δ i j hij = 0 := by
  letI : Epi (homologyMap S.g i) := h.epi_g
  apply (cancel_epi (homologyMap S.g i)).mp
  rw [hS.comp_δ, comp_zero]

/-- **An actual splitting of the original complex sequence kills every connecting map.**
For abelian \(C\), arbitrary shape \(c\), native splitting \(h:S\), and
\(c(i,j)\), the original short-exact connecting map is zero. The source
splitting earns the ordinary homology splitting through the native additive functor.

Source: derived here. -/
theorem ordinarySplitSequence_connecting_zero (h : S.Splitting)
    (i j : I) (hij : c.Rel i j) : h.shortExact.δ i j hij = 0 :=
  ordinaryHomologySequenceSplitting_connecting_zero h.shortExact i j hij
    (ordinaryHomologySequenceSplitting h i)

/-- **Additive coefficients preserve the earned native connecting-map collapse.**
For actual native splitting \(h:S\), additive \(F:C\to D\) between
abelian categories, arbitrary shape \(c\), and \(c(i,j)\), the original
mapped sequence has its native splitting and its actual connecting map is zero.
No general exactness of \(F\) is assumed.

Source: derived here. -/
theorem ordinarySplitSequence_mapped_connecting_zero (h : S.Splitting)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    (h.map (F.mapHomologicalComplex c)).shortExact.δ i j hij = 0 :=
  ordinarySplitSequence_connecting_zero (h.map (F.mapHomologicalComplex c)) i j hij

/-- **Both actual native connecting maps vanish at a split source degree.**
Under the original abelian-category and native complex-sequence splitting
hypotheses, any two relations \(c(p,i)\), \(c(i,q)\) give
\(\delta_{p,i}=0\) and \(\delta_{i,q}=0\), hence the original finite
homology sequence is short exact in that degree.

Source: derived here. -/
theorem ordinarySplitSequence_adjacent_connecting_zero (h : S.Splitting)
    (p i q : I) (hpi : c.Rel p i) (hiq : c.Rel i q) :
    h.shortExact.δ p i hpi = 0 ∧ h.shortExact.δ i q hiq = 0 :=
  ⟨ordinarySplitSequence_connecting_zero h p i hpi,
    ordinarySplitSequence_connecting_zero h i q hiq⟩

end HomologicalComplex
