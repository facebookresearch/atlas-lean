# Separation by gel electrophoresis

Gel electrophoresis separates charged macromolecules by their motion in an electric field through a porous gel: the sign of a molecule's net charge sets its direction, and nucleic acids, negatively charged at neutral or basic pH through their phosphate groups, move toward the positive electrode with smaller fragments moving faster through the gel's pores, so position after a run reflects size. This node collects what a precise treatment needs; its quantitative size–mobility relations are empirical calibrations, not general laws.

**Scope.** The node covers: the direction of migration of a molecule of mean charge $Z$ at the buffer pH, toward the positive electrode when $Z<0$, toward the negative electrode when $Z>0$, and no net drift at $Z=0$, which for amino acids and proteins is the [isoelectric point](../amino-acid-acid-base-chemistry/isoelectric-point.md); the separation of nucleic acid fragments, negatively charged at neutral and basic pH, by size in a gel matrix, read against a molecular-weight standard run alongside; and its use in blotting. It does not cover laboratory procedure.

## Context

Undergraduate molecular biology and biochemistry. Electrophoresis is where the abstract mean charge of the amino-acid pages becomes observable: a mixture of proteins at a pH between their isoelectric points separates into species moving in opposite directions. Separation by size of DNA fragments underlies restriction mapping, PCR product checks and Southern blotting.

## Depends on

- [Isoelectric point](../amino-acid-acid-base-chemistry/isoelectric-point.md)
- [Electrophoretic mobility](electrophoretic-mobility.md)
- [Sign of the electrophoretic mobility of an ion](sign-of-the-electrophoretic-mobility-of-an-ion.md)
- [Size separation of linear DNA in agarose gels](size-separation-of-linear-dna-in-agarose-gels.md)

## Proof depends on

None.

## Expansion

The [electrophoretic mobility](electrophoretic-mobility.md), the [sign of the mobility of an ion](sign-of-the-electrophoretic-mobility-of-an-ion.md) in the dilute Nernst–Planck model, and the qualitative [size separation of linear DNA in agarose gels](size-separation-of-linear-dna-in-agarose-gels.md) have their own pages. A faithful expansion still needs, each on its own page and each resting on a settling source:

1. *Direction from mean charge*: for a molecule whose protonation states interconvert, the sign of its mean drift velocity at the buffer pH in terms of its mean charge $Z$, with the hypotheses (for example a common mobility per unit force for all its protonation states) under which it is the sign of $Z$, and so zero drift at the [isoelectric point](../amino-acid-acid-base-chemistry/isoelectric-point.md).
2. *Size calibration* (empirical, not a theorem): within a stated window of sizes, gel concentration and field, the migration distance $d$ of linear double-stranded DNA is approximately a decreasing affine function of $\log(\text{length})$; a size is estimated by interpolation between ladder bands, never by extrapolation, and the relation fails for supercoiled or very long molecules. Its interface would be a monotone calibration map fitted to the ladder of one gel, with the window as a hypothesis.
3. *SDS–PAGE* (empirical): denatured proteins coated with dodecyl sulfate move with relative mobility approximately affine in $\log(\text{mass})$ over a range; the same interface applies.
4. *Blotting*: the use in blotting named in the scope above.

Each quantitative clause of items 2 and 3 needs a settling source that states the window in which it holds.

## Sources

- OpenStax, *Biology 2e* (2018), Section 17.1 "Biotechnology", subsection "Gel Electrophoresis" (nucleic acids are negatively charged at neutral or basic pH and move toward the positive electrode; smaller molecules move faster through the pores; molecular-weight standards; bands at distances determined by size; genomic DNA as a smear) and the subsection on Southern and Northern blotting, <https://openstax.org/books/biology-2e/pages/17-1-biotechnology>.
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2 (electrophoresis of proteins: those above their isoelectric point move toward the positive electrode, those below toward the negative electrode, Figure 26.3), <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, first subsection (direction of migration relative to the isoelectric point; the source's parenthetical calling the anode the negative electrode is not followed here).
