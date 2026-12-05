# Wobble pairing at the third codon position

Under Crick's wobble rules, an anticodon whose first base is C or A reads one codon third base, one whose first base is G or U reads two, and one whose first base is inosine reads three; and a set of third bases that anticodons are to read, with none of them reading anything outside the set, can be read that way for only nine of the fifteen nonempty sets, never for C alone or A alone.

**Setting.** A codon is read 5′ to 3′ as in the [codon page](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md), here with U in place of T. Codon and anticodon pair antiparallel, so the first (5′) base $a$ of the anticodon pairs with the third (3′) base of the codon, while the first two codon bases are taken to pair only with their Watson–Crick partners. Let $\Sigma=\{\mathrm A,\mathrm C,\mathrm G,\mathrm U\}$ and let $\mathrm I$ be inosine. For $a\in\Sigma\cup\{\mathrm I\}$, let $R(a)\subseteq\Sigma$ be the set of codon third bases that an anticodon with first base $a$ may pair with, as Crick printed it (Table 1 of the source):

| First anticodon base $a$ | Third codon bases in $R(a)$ |
| --- | --- |
| U | A, G |
| C | G |
| A | U |
| G | U, C |
| I | U, C, A |

For a nonempty set $T\subseteq\Sigma$ of third bases, an *exact reading* of $T$ is a list of first bases $a_1,\dots,a_m$ with $R(a_1)\cup\dots\cup R(a_m)=T$; no anticodon of the list then reads a third base outside $T$.

**Statement.**

1. $|R(\mathrm C)|=|R(\mathrm A)|=1$, $|R(\mathrm G)|=|R(\mathrm U)|=2$ and $|R(\mathrm I)|=3$.
2. The first bases that may read each third base are: U is read by A, G and I; C by G and I; A by U and I; G by C and U. So every first base that reads C also reads U, and every first base that reads A reads G or reads both U and C.
3. Of the 15 nonempty sets $T\subseteq\Sigma$, exactly nine have an exact reading, and for each the least number of anticodons in one is:

    | $T$ | Least $m$ | One list |
    | --- | --- | --- |
    | U | 1 | A |
    | G | 1 | C |
    | U, C | 1 | G |
    | A, G | 1 | U |
    | U, C, A | 1 | I |
    | U, G | 2 | C, A |
    | U, C, G | 2 | G, C |
    | U, A, G | 2 | U, A |
    | U, C, A, G | 2 | U, G |

    The other six sets have no exact reading: $\{\mathrm C\}$, $\{\mathrm A\}$, $\{\mathrm U,\mathrm A\}$, $\{\mathrm C,\mathrm A\}$, $\{\mathrm C,\mathrm G\}$ and $\{\mathrm C,\mathrm A,\mathrm G\}$. In particular a third base C alone or A alone cannot be read.
4. If A is left out of the first bases, the sets $\{\mathrm U\}$, $\{\mathrm U,\mathrm G\}$ and $\{\mathrm U,\mathrm A,\mathrm G\}$ lose their exact readings, and the other six sets that had one keep it with the same least $m$.

## Context

Molecular biology of translation. The source proposes that the first two codon bases pair strictly while the third has some play, and prints Table 1 above; it states as a prediction that it is not possible to code for either C alone or A alone, as in item 3. It also writes that inosine seems likely to be formed enzymically from an adenine in the nascent RNA, so that A in this position may be rare or absent, which is the case of item 4. The page records the rules as the source printed them and the arithmetic they imply. It does not claim that they describe every organism or every modified base, does not use the genetic code table, and does not name an amino acid or a tRNA. Items 1–4 are computed here from Table 1; they are not quoted from the sources.

## Depends on

- [Codon as a triple of nucleotides](../../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md)

## Proof depends on

None.

## Expansion

*Source status.* Table 1 and the prediction about C alone and A alone are printed by the source; the antiparallel pairing of the first anticodon base with the third codon base is stated in the second source. Items 1–4 are computed here.

*Enumeration.* Item 1 counts the rows of the table. Item 2 reads the table by columns: U appears in the rows A, G and I, C in the rows G and I, A in the rows U and I, and G in the rows C and U. For item 3, an exact reading of $T$ may use only first bases with $R(a)\subseteq T$, since any other would read a base outside $T$. For $T=\{\mathrm C\}$ and $T=\{\mathrm A\}$ no such $a$ reads the base: the first bases reading C are G and I, which also read U, and those reading A are U and I, which also read G or U and C. Checking all 15 sets this way gives the table: the nine listed sets are exactly those covered by the sets $R(a)\subseteq T$, with one set enough when $T$ is itself some $R(a)$ and two needed otherwise, since no $R(a)$ has more than three elements. For item 4, remove the row of A: the three sets whose exact readings all used A, namely $\{\mathrm U\}$, $\{\mathrm U,\mathrm G\}$ and $\{\mathrm U,\mathrm A,\mathrm G\}$, have none, while $\{\mathrm G\}$ (by C), $\{\mathrm U,\mathrm C\}$ (by G), $\{\mathrm A,\mathrm G\}$ (by U), $\{\mathrm U,\mathrm C,\mathrm A\}$ (by I), $\{\mathrm U,\mathrm C,\mathrm G\}$ (by G and C) and $\Sigma$ (by U and G) keep a reading without A.

## Sources

- F. H. C. Crick, "Codon–anticodon pairing: the wobble hypothesis", *Journal of Molecular Biology* 19(2) (1966), 548–555, <https://doi.org/10.1016/S0022-2836(66)80022-0>; scan of the full paper read at the National Library of Medicine digital collections, <https://collections.nlm.nih.gov/pdf/nlm:nlmuid-101584582X420-doc>: the abstract (strict pairing in the first two positions, wobble in the third), Table 1 on page 552 ("Pairing at the third position of the codon"), the footnote on inosine and adenine, and the prediction that it is not possible to code for C alone or A alone.
- *7.6: The Wobble Hypothesis*, Biology LibreTexts, Modern Genetics, <https://bio.libretexts.org/Workbench/Modern_Genetics/07%3A_Molecular_Genetics_I_-_Molecular_Biology_of_Gene_Expression/7.06%3A_The_Wobble_Hypothesis>: the 5′ base of the anticodon binds the 3′ base of the codon; the rules for C or A, for U or G and for inosine (page last modified 15 October 2024).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 32, "Protein Synthesis", Section IV.B, "Wobble hypothesis".
