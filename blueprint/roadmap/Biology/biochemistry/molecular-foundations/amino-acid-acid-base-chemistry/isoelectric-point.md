# Isoelectric point

The isoelectric point is a pH at which a molecule's mean charge is zero. Mean charge is an ensemble average, so zero mean charge does not require every molecule to be in a neutral protonation state.

**Setting.** Fix a molecule and its protonation-equilibrium model, including its acid dissociation constants and the solution conditions to which they apply. Write $Z(\mathrm{pH})$ for its [mean charge](proton-binding-polynomial-and-mean-charge.md), in units of the elementary charge, at a real pH.

**Definition.** A real value $pI$ is an **isoelectric point** of this model when

$$Z(pI)=0.$$

This condition defines an isoelectric point; it does not assert that an arbitrary molecule has one. A protein's value computed from residue $pK_a$ values is a model estimate, not a measured isoelectric point. The constants and the effects omitted by the model affect that estimate.

## Context

Undergraduate biochemistry. For the amino acids in the textbook treatment, the net charge is positive below the isoelectric point and negative above it. This is the basis of their separation by charge: they migrate toward the negative electrode below $pI$ and the positive electrode above it. The [two-ionization case](isoelectric-point-of-an-amino-acid-with-two-ionizations.md) relates $pI$ to the two macroscopic acid constants; a protein's estimate instead uses the charges of its ionizable groups and termini.

## Depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)

## Proof depends on

None.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2: the isoelectric point as the pH at which an amino acid is balanced between cationic and anionic forms, a protein's overall $pI$, and migration toward the positive electrode above $pI$ and toward the negative electrode below it (Figure 26.3), <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods: the isoelectric point as the pH at which net charge is zero, computation from charge contributions, and the difference between computed and experimental isoelectric points.
