# Ionization constants of the twenty standard amino acids

An exposition of reference data: for each of the twenty α-amino acids commonly found in proteins, its codes, its side chain, the class of that side chain, and the tabulated macroscopic $pK_a$ values of the free amino acid in water, from which charges and isoelectric points on the neighbouring pages are computed.

**The table.** For each of the twenty standard amino acids the table below records

- its three-letter and one-letter codes and its side chain $R$ in $\mathrm{H_2N{-}CH(R){-}COOH}$ (for proline the side chain closes a pyrrolidine ring with the α-amino nitrogen, a secondary amine);
- its class: *neutral* side chain (15 amino acids), *acidic* (Asp, Glu: a side-chain carboxylic acid) or *basic* (Lys, Arg, His: a basic nitrogen); Cys (thiol) and Tyr (phenol) are classed as neutral but have weakly acidic side chains;
- the numbers $pK_{\alpha\text{-COOH}}$, $pK_{\alpha\text{-NH}_3^+}$ and, for the seven amino acids with an ionizable side chain, $pK_R$, each dimensionless, $pK=-\log_{10}(K_a/1\,\mathrm M)$;
- the tabulated isoelectric point $pI$.

| Amino acid | Codes | Side chain $R$ | Class | $pK_{\alpha\text{-COOH}}$ | $pK_{\alpha\text{-NH}_3^+}$ | $pK_R$ | $pI$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Alanine | Ala, A | methyl | neutral | 2.34 | 9.69 | — | 6.01 |
| Asparagine | Asn, N | carbamoylmethyl | neutral | 2.02 | 8.80 | — | 5.41 |
| Cysteine | Cys, C | sulfanylmethyl (thiol) | neutral, weakly acidic side chain | 1.96 | 10.28 | 8.18 | 5.07 |
| Glutamine | Gln, Q | 2-carbamoylethyl | neutral | 2.17 | 9.13 | — | 5.65 |
| Glycine | Gly, G | hydrogen | neutral | 2.34 | 9.60 | — | 5.97 |
| Isoleucine | Ile, I | (S)-butan-2-yl | neutral | 2.36 | 9.68 | — | 6.02 |
| Leucine | Leu, L | 2-methylpropyl | neutral | 2.36 | 9.60 | — | 5.98 |
| Methionine | Met, M | 2-(methylsulfanyl)ethyl | neutral | 2.28 | 9.21 | — | 5.74 |
| Phenylalanine | Phe, F | benzyl | neutral | 1.83 | 9.13 | — | 5.48 |
| Proline | Pro, P | propane-1,3-diyl ring to N | neutral | 1.99 | 10.60 | — | 6.30 |
| Serine | Ser, S | hydroxymethyl | neutral | 2.21 | 9.15 | — | 5.68 |
| Threonine | Thr, T | (R)-1-hydroxyethyl | neutral | 2.09 | 9.10 | — | 5.60 |
| Tryptophan | Trp, W | (1H-indol-3-yl)methyl | neutral | 2.38 | 9.39 | — | 5.89 |
| Tyrosine | Tyr, Y | 4-hydroxybenzyl (phenol) | neutral, weakly acidic side chain | 2.20 | 9.11 | 10.07 | 5.66 |
| Valine | Val, V | propan-2-yl | neutral | 2.32 | 9.62 | — | 5.96 |
| Aspartic acid | Asp, D | carboxymethyl | acidic | 1.88 | 9.60 | 3.65 | 2.77 |
| Glutamic acid | Glu, E | 2-carboxyethyl | acidic | 2.19 | 9.67 | 4.25 | 3.22 |
| Arginine | Arg, R | 3-guanidinopropyl | basic | 2.17 | 9.04 | 12.48 | 10.76 |
| Histidine | His, H | (1H-imidazol-5-yl)methyl, PubChem's name; the 4-yl tautomer is the same amino acid | basic | 1.82 | 9.17 | 6.00 | 7.59 |
| Lysine | Lys, K | 4-aminobutyl | basic | 2.18 | 8.95 | 10.53 | 9.74 |

The values are approximate, two-decimal, and specific to the free amino acid in water as tabulated; neither OpenStax nor the database quotation of the Merck Index used below states temperature or ionic strength. They are macroscopic constants of successive proton losses, labelled by group as in the source; the labels do not make them site-specific constants (see the [proton binding polynomial](proton-binding-polynomial-and-mean-charge.md)). Residues inside peptides and proteins have different, environment-dependent $pK_a$ values, and the α-groups disappear in peptide bonds except at the termini, so this table is not a table of residue $pK_a$ values.

**Choices made.** Every value follows OpenStax Table 26.1 except two. That table prints $pK_{\alpha\text{-COOH}}=2.83$ for tryptophan and $pK_{\alpha\text{-NH}_3^+}=9.60$ for isoleucine, which contradict its own $pI$ column under its own rule (the mean of the two constants flanking the neutral species gives $6.11\ne5.89$ and $5.98\ne6.02$). The values used here, $2.38$ for tryptophan and $9.68$ for isoleucine, are those of the *Merck Index* (14th edition) as quoted in the Hazardous Substances Data Bank records HSDB 4142 (L-tryptophan) and HSDB 7798 (L-isoleucine) shown by PubChem (accessed 2026-11-30). The same PubChem section lists other entries from other databases and from Kortüm et al. (1961), some for other conditions (for isoleucine $2.37$ at 0 °C); the Merck values were selected because, with them, the rule reproduces the table's own $pI$ values $5.89$ and $6.02$. With these two values every tabulated $pI$ equals the mean of its two flanking constants to within $0.01$ (Val: $5.97$ against $5.96$, a rounding difference).

## Context

Undergraduate organic chemistry and biochemistry. The table supplies parameters only. The textbook rule for $pI$, the mean of the two constants flanking the neutral species, is exact for an amino acid with two ionizations ([two ionizations](isoelectric-point-of-an-amino-acid-with-two-ionizations.md)) and is used for the seven with ionizable side chains as a teaching approximation; in the model, the isoelectric point is the zero of the mean charge ([isoelectric point](isoelectric-point.md)). Computed residue charges and protein isoelectric points depend on which published residue $pK_a$ set is used, and those sets differ. The [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md), the [mean charge](proton-binding-polynomial-and-mean-charge.md) and the isoelectric-point pages take $pK_a$ values as inputs and hold for any values, so a reader may substitute another published dataset.

## Depends on

None.

## Proof depends on

None.

## Expansion

The tabulated empirical values are parameters with their provenance, not mathematical assertions. The check of the $pI$ column against the textbook rule is arithmetic: for a neutral side chain the mean of $pK_{\alpha\text{-COOH}}$ and $pK_{\alpha\text{-NH}_3^+}$, for Asp, Glu, Cys and Tyr the mean of the two smallest constants, and for Lys, Arg and His the mean of the two largest.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.1 "Structures of Amino Acids", Table 26.1 (names, codes, molecular weights, $pK_a$ values and $pI$) and the text on side-chain classes, proline as a secondary amine, and the weakly acidic Cys and Tyr side chains, <https://openstax.org/books/organic-chemistry/pages/26-1-structures-of-amino-acids>; Section 26.2, the rule for $pI$ as the mean of the two constants involving the neutral zwitterion, <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
- M. J. O'Neil (ed.), *The Merck Index*, 14th edition, Merck and Co. (2006): L-tryptophan, p. 1682 ($pK_1=2.38$, carboxylic acid; $pK_2=9.39$, primary amine) and L-isoleucine, p. 896 ($pK_1=2.36$; $pK_2=9.68$); the book itself was not opened; the values were read as quoted from that edition in Hazardous Substances Data Bank records HSDB 4142 and HSDB 7798, shown by PubChem (accessed 2026-11-30) in the "Dissociation Constants" section of compounds 6305 and 6306, <https://pubchem.ncbi.nlm.nih.gov/rest/pug_view/data/compound/6305/JSON?heading=Dissociation+Constants> and <https://pubchem.ncbi.nlm.nih.gov/rest/pug_view/data/compound/6306/JSON?heading=Dissociation+Constants>.
- Side-chain names follow the IUPAC names of the L-amino acids in PubChem (for example (2S)-2-amino-3-(1H-indol-3-yl)propanoic acid for tryptophan), <https://pubchem.ncbi.nlm.nih.gov/>.
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, first subsection (the seven ionizable side chains; residue $pK_a$ values depend on solvent exposure, interactions and modifications, and several published residue $pK_a$ sets differ).
