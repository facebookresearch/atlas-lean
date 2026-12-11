/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Motif-context enrichment of mutations and the minimal attributable count

Fix one tumour sample and a mutational motif, such as the APOBEC target `TCA` (mutated base `C`;
the reverse complement `TGA` is counted with it). Let `Mut_TCA` be the number of `C → T` or
`C → G` mutations at `TCA` sites, `Mut_C` the number of all `C → T` or `C → G` mutations, and
`Con_TCA` and `Con_C` the numbers of `TCA` motifs and of cytosines (both strands) in the 41-mers
centred on the mutations of the sample. The enrichment of mutations at the motif is

`E_TCA = (Mut_TCA / Con_TCA) / (Mut_C / Con_C) = Mut_TCA Con_C / (Mut_C Con_TCA)`,

which Roberts et al. (2013) define for the motif `TCW` and Chan et al. (2015) compute for `TCA`,
and the minimal number of motif mutations attributable to the motif-specific process is

`Min_TCA = Mut_TCA (E_TCA - 1) / E_TCA`  (Chan et al. 2015).

When the four counts are positive, `Min_TCA = Mut_TCA - Mut_C Con_TCA / Con_C`: the excess of the
observed motif mutations over the `Mut_C Con_TCA / Con_C` expected if cytosine mutations fell on
motifs in proportion to motif abundance. Hence `Min_TCA > 0` exactly when `E_TCA > 1`, and
`Min_TCA ≤ Mut_TCA`.

The counts are natural numbers, and `E_TCA` and `Min_TCA` real numbers.

## Main definitions and results

* `minAttributableCount`: the minimal attributable count `Min_TCA`, with the enrichment `E_TCA`
  written inline.
* `minAttributableCount_spec`: for positive counts and `E_TCA` given by its first expression,
  its second expression, `Min_TCA = Mut_TCA (E_TCA - 1) / E_TCA`,
  `Min_TCA = Mut_TCA - Mut_C Con_TCA / Con_C`, `0 < Min_TCA ↔ 1 < E_TCA` and
  `Min_TCA ≤ Mut_TCA`.

## References

* K. Chan, S. A. Roberts, L. J. Klimczak et al., "An APOBEC3A hypermutation signature is
  distinguishable from the signature of background mutagenesis by APOBEC3B in human cancers",
  *Nature Genetics* 47(9) (2015), 1067–1072, Online Methods, "Enrichment calculations" and
  "Estimating the number of mutations created by APOBEC(s)".
  https://doi.org/10.1038/ng.3378
* S. A. Roberts, M. S. Lawrence, L. J. Klimczak et al., "An APOBEC cytidine deaminase
  mutagenesis pattern is widespread in human cancers", *Nature Genetics* 45(9) (2013), 970–976,
  On-Line Methods, "Enrichment". https://doi.org/10.1038/ng.2702
-/

namespace Domains.Biology.CancerGenomics.MotifEnrichment

/-- **Motif-context enrichment of mutations and the minimal attributable count** (Chan et al.
2015, Online Methods, "Enrichment calculations" and "Estimating the number of mutations created
by APOBEC(s)"; Roberts et al. 2013, On-Line Methods, "Enrichment"). Fix one tumour sample and a
mutational motif, such as the APOBEC target `TCA` (mutated base `C`, counted together with its
reverse complement `TGA`). Let `mutMotif = Mut_TCA` be the number of `C → T` or `C → G`
mutations at `TCA` sites, `mutC = Mut_C` the number of all `C → T` or `C → G` mutations, and
`conMotif = Con_TCA` and `conC = Con_C` the numbers of `TCA` motifs and of cytosines (both
strands) in the 41-mers centred on the mutations of the sample. The enrichment of mutations at
the motif is

`E_TCA = (Mut_TCA / Con_TCA) / (Mut_C / Con_C) = Mut_TCA Con_C / (Mut_C Con_TCA)`,

and the minimal number of motif mutations attributable to the motif-specific process is

`Min_TCA = Mut_TCA (E_TCA - 1) / E_TCA`,

the value of this definition, which writes `E_TCA` by its second expression. Both are defined
when the four counts are positive; otherwise Lean's `x / 0 = 0` gives them values the source
does not define. `minAttributableCount_spec` proves, for positive counts, that the two
expressions of `E_TCA` agree, that
`Min_TCA = Mut_TCA - Mut_C Con_TCA / Con_C`, that `Min_TCA > 0` exactly when `E_TCA > 1`, and
that `Min_TCA ≤ Mut_TCA`. -/
@[expose] public noncomputable def minAttributableCount (mutMotif mutC conMotif conC : ℕ) : ℝ :=
  let E : ℝ := mutMotif * conC / (mutC * conMotif)
  mutMotif * (E - 1) / E

/-- **The minimal attributable count as an excess over the motif-proportional expectation**
(Chan et al. 2015, Online Methods, "Estimating the number of mutations created by APOBEC(s)").
Let `Mut_TCA = mutMotif`, `Mut_C = mutC`, `Con_TCA = conMotif` and `Con_C = conC` be the counts
of `minAttributableCount`, all positive, and let
`E = E_TCA = (Mut_TCA / Con_TCA) / (Mut_C / Con_C)` be the enrichment. Then:

1. `E = Mut_TCA Con_C / (Mut_C Con_TCA)`;
2. `Min_TCA = minAttributableCount Mut_TCA Mut_C Con_TCA Con_C = Mut_TCA (E - 1) / E`;
3. `Min_TCA = Mut_TCA - Mut_C Con_TCA / Con_C`, the excess of the observed motif mutations over
   the count expected if cytosine mutations fell on motifs in proportion to motif abundance;
4. `0 < Min_TCA` if and only if `1 < E`;
5. `Min_TCA ≤ Mut_TCA`. -/
public theorem minAttributableCount_spec {mutMotif mutC conMotif conC : ℕ}
    (hmutMotif : 0 < mutMotif) (hconMotif : 0 < conMotif) (hmutC : 0 < mutC) (hconC : 0 < conC)
    {E : ℝ}
    (hE : E = (mutMotif / conMotif) / (mutC / conC)) :
    E = mutMotif * conC / (mutC * conMotif) ∧
    minAttributableCount mutMotif mutC conMotif conC = mutMotif * (E - 1) / E ∧
    minAttributableCount mutMotif mutC conMotif conC = mutMotif - mutC * conMotif / conC ∧
    (0 < minAttributableCount mutMotif mutC conMotif conC ↔ 1 < E) ∧
    minAttributableCount mutMotif mutC conMotif conC ≤ mutMotif := by
  have ha : (0 : ℝ) < mutMotif := by exact_mod_cast hmutMotif
  have hk : (0 : ℝ) < conMotif := by exact_mod_cast hconMotif
  have hm : (0 : ℝ) < mutC := by exact_mod_cast hmutC
  have hc : (0 : ℝ) < conC := by exact_mod_cast hconC
  have hE' : E = mutMotif * conC / (mutC * conMotif) := by
    rw [hE]
    field_simp
  have hmin : minAttributableCount mutMotif mutC conMotif conC = mutMotif * (E - 1) / E := by
    rw [hE']
    rfl
  have hexcess : minAttributableCount mutMotif mutC conMotif conC =
      mutMotif - mutC * conMotif / conC := by
    rw [hmin, hE']
    field_simp
  refine ⟨hE', hmin, hexcess, ?_, ?_⟩
  · rw [hexcess, hE', sub_pos, div_lt_iff₀ hc, one_lt_div (by positivity)]
  · rw [hexcess]
    have : (0 : ℝ) ≤ mutC * conMotif / conC := by positivity
    linarith

end Domains.Biology.CancerGenomics.MotifEnrichment
