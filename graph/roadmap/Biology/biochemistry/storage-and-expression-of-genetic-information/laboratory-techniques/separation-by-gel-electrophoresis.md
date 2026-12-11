# Separation by gel electrophoresis

Gel electrophoresis separates charged macromolecules by their motion in an electric field through a porous gel: the sign of a molecule's net charge sets its direction, and nucleic acids, negatively charged at neutral or basic pH through their phosphate groups, move toward the positive electrode with smaller fragments moving faster through the gel's pores, so position after a run reflects size. This node collects what a precise treatment needs; its quantitative size–mobility relations are empirical calibrations, not general laws.

**Scope.** The node covers: the direction of migration of a molecule of mean charge $Z$ at the buffer pH, toward the positive electrode when $Z<0$, toward the negative electrode when $Z>0$, and no net drift at $Z=0$, which for amino acids and proteins is the [isoelectric point](../../protein-structure-and-function/amino-acid-acid-base-chemistry/isoelectric-point.md); the separation of nucleic acid fragments, negatively charged at neutral and basic pH, by size in a gel matrix, read against a molecular-weight standard run alongside; and its use in blotting. It does not cover laboratory procedure.

## Context

Undergraduate molecular biology and biochemistry. Electrophoresis is where the abstract mean charge of the amino-acid pages becomes observable: a mixture of proteins at a pH between their isoelectric points separates into species moving in opposite directions. Separation by size of DNA fragments underlies restriction mapping, PCR product checks and Southern blotting.

## Depends on

- [Isoelectric point](../../protein-structure-and-function/amino-acid-acid-base-chemistry/isoelectric-point.md)

## Proof depends on

None.

## Expansion

A faithful expansion would add, each on its own page and each resting on a settling source:

1. *Electrophoretic mobility* (definition): for a particle with steady drift velocity $\mathbf v$ in a uniform field $\mathbf E$ (V m$^{-1}$), the mobility $\mu$ with $\mathbf v=\mu\mathbf E$ (m$^2$ V$^{-1}$ s$^{-1}$); $\mu<0$ means motion toward the positive electrode (the anode).
2. *Direction from charge* (lemma, in an explicit model): if the steady drift balances the electric force $Ze\mathbf E$ against a friction $-f\mathbf v$ with $f>0$, then $\mu=Ze/f$, so the sign of $\mu$ is the sign of the mean charge $Z$ and $\mu=0$ exactly at $\mathrm{pH}=pI$. This is a model hypothesis; screening by the buffer's ions and the gel matrix change the magnitude, and the sign rule is the part used in practice.
3. *Size calibration* (empirical, not a theorem): within a stated window of sizes, gel concentration and field, the migration distance $d$ of linear double-stranded DNA is approximately a decreasing affine function of $\log(\text{length})$; a size is estimated by interpolation between ladder bands, never by extrapolation, and the relation fails for supercoiled or very long molecules. Its interface would be a monotone calibration map fitted to the ladder of one gel, with the window as a hypothesis.
4. *SDS–PAGE* (empirical): denatured proteins coated with dodecyl sulfate move with relative mobility approximately affine in $\log(\text{mass})$ over a range; the same interface applies.

Each quantitative clause of items 3 and 4 needs a settling source that states the window in which it holds.

## Sources

- OpenStax, *Biology 2e* (2018), Section 17.1 "Biotechnology", subsection "Gel Electrophoresis" (nucleic acids are negatively charged at neutral or basic pH and move toward the positive electrode; smaller molecules move faster through the pores; molecular-weight standards; bands at distances determined by size; genomic DNA as a smear) and the subsection on Southern and Northern blotting, <https://openstax.org/books/biology-2e/pages/17-1-biotechnology>.
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2 (electrophoresis of proteins: those above their isoelectric point move toward the positive electrode, those below toward the negative electrode, Figure 26.3), <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, first subsection (direction of migration relative to the isoelectric point; the source's parenthetical calling the anode the negative electrode is not followed here).
