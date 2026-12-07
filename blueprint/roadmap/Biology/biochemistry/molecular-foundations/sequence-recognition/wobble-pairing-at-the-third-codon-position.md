# Wobble pairing at the third codon position

Under Crick's wobble rules, an anticodon whose first base is C or A reads one codon third base, one whose first base is G or U reads two, and one whose first base is inosine reads three; Crick predicts that it is not possible to code for C alone or for A alone.

**Setting.** A codon is read 5′ to 3′ as in the [codon page](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md), here with U in place of T. Codon and anticodon pair antiparallel, so the first (5′) base $a$ of the anticodon pairs with the third (3′) base of the codon, while the first two codon bases are taken to pair only with their Watson–Crick partners. Let $\Sigma=\{\mathrm A,\mathrm C,\mathrm G,\mathrm U\}$ and let $\mathrm I$ be inosine. For $a\in\Sigma\cup\{\mathrm I\}$, let $R(a)\subseteq\Sigma$ be the set of codon third bases that an anticodon with first base $a$ may pair with, as Crick printed it (Table 1 of the source):

| First anticodon base $a$ | Third codon bases in $R(a)$ |
| --- | --- |
| U | A, G |
| C | G |
| A | U |
| G | U, C |
| I | U, C, A |

**Statement.** $|R(\mathrm C)|=|R(\mathrm A)|=1$, $|R(\mathrm G)|=|R(\mathrm U)|=2$ and $|R(\mathrm I)|=3$.

## Context

Molecular biology of translation. The source proposes that the first two codon bases pair strictly while the third has some play, and prints Table 1 above; it states as a prediction that it is not possible to code for either C alone or A alone. It also writes that inosine seems likely to be formed enzymically from an adenine in the nascent RNA, so that A in this position may be rare or absent. The page records the rules as the source printed them. It does not claim that they describe every organism or every modified base, does not use the genetic code table, and does not name an amino acid or a tRNA.

## Depends on

- [Codon as a triple of nucleotides](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md)

## Proof depends on

None.

## Expansion

*Source status.* Table 1 and the prediction about C alone and A alone are printed by the source; the antiparallel pairing of the first anticodon base with the third codon base is stated in the second source.

## Sources

- F. H. C. Crick, "Codon–anticodon pairing: the wobble hypothesis", *Journal of Molecular Biology* 19(2) (1966), 548–555, <https://doi.org/10.1016/S0022-2836(66)80022-0>; scan of the full paper read at the National Library of Medicine digital collections, <https://collections.nlm.nih.gov/pdf/nlm:nlmuid-101584582X420-doc>: the abstract (strict pairing in the first two positions, wobble in the third), Table 1 on page 552 ("Pairing at the third position of the codon"), the footnote on inosine and adenine, and the prediction that it is not possible to code for C alone or A alone.
- *7.6: The Wobble Hypothesis*, Biology LibreTexts, Modern Genetics, <https://bio.libretexts.org/Workbench/Modern_Genetics/07%3A_Molecular_Genetics_I_-_Molecular_Biology_of_Gene_Expression/7.06%3A_The_Wobble_Hypothesis>: the 5′ base of the anticodon binds the 3′ base of the codon; the rules for C or A, for U or G and for inosine (page last modified 15 October 2024).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 32, "Protein Synthesis", Section IV.B, "Wobble hypothesis".
