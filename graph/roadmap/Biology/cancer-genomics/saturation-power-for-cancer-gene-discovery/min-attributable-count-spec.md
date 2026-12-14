# The minimal attributable count as an excess over the motif-proportional expectation

(Chan et al. 2015, Online Methods, "Estimating the number of mutations created by APOBEC(s)").
Let `Mut_TCA = mutMotif`, `Mut_C = mutC`, `Con_TCA = conMotif` and `Con_C = conC` be the counts
of `minAttributableCount`, all positive, and let
`E = E_TCA = (Mut_TCA / Con_TCA) / (Mut_C / Con_C)` be the enrichment. Then:

1. `E = Mut_TCA Con_C / (Mut_C Con_TCA)`;
2. `Min_TCA = minAttributableCount Mut_TCA Mut_C Con_TCA Con_C = Mut_TCA (E - 1) / E`;
3. `Min_TCA = Mut_TCA - Mut_C Con_TCA / Con_C`, the excess of the observed motif mutations over
   the count expected if cytosine mutations fell on motifs in proportion to motif abundance;
4. `0 < Min_TCA` if and only if `1 < E`;
5. `Min_TCA ≤ Mut_TCA`.
