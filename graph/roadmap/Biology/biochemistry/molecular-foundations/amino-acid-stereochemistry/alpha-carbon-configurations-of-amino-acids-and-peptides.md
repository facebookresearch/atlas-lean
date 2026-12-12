# α-carbon configurations of amino acids and peptides

Every common amino acid except glycine has a chirality centre at its α carbon and so comes as two enantiomers, L and D. A peptide of $n$ residues of which $g$ are glycine therefore has $2^{\,n-g}$ possible patterns of α-carbon configurations, of which exactly one, all L, is the pattern used in proteins; an amino acid with a second chirality centre, such as threonine, has four stereoisomers.

**Setting.** Among the 20 common amino acids, glycine, $\mathrm{H_2NCH_2CO_2H}$, has two hydrogens on its α carbon; each of the other 19 has four different groups on its α carbon, which is therefore a chirality centre with two configurations, labelled L and D. A peptide of length $n\ge1$ is a chain of $n$ amino-acid residues in a fixed order; here only the α carbons are considered, and an *α-configuration pattern* of a peptide with a fixed sequence assigns L or D to each of its non-glycine residues. A molecule with $c\ge0$ chirality centres and no configuration that is its own mirror image has exactly $2^c$ stereoisomers, one for each assignment of configurations.

**Statement.**

1. Of the 20 common amino acids, exactly 19 have a chiral α carbon, and each of them has exactly two α-carbon configurations; glycine has none.
2. A peptide whose sequence has $n$ residues, $g$ of them glycine, has exactly $2^{\,n-g}$ α-configuration patterns. Exactly one of them makes every non-glycine residue L, and switching every residue between L and D is a pairing of the patterns with no fixed point when $n-g\ge1$.
3. Threonine, with chirality centres at carbons 2 and 3, has exactly $2^2=4$ stereoisomers: its L and D forms and the L and D forms of a diastereomer.

## Context

Protein chemistry. The first source states that, except for glycine, the α carbons of amino acids are chirality centres, so two enantiomers of each are possible but only one is used to build proteins, and that threonine has two chirality centres. Items 1–3 are counted here and are not quoted from the sources. The page counts configurations at the α carbon (and, for item 3, at a second centre); it does not count other stereo features such as the planar peptide bond, does not deal with residues other than the 20 common ones, and says nothing about which D residues occur in nature.

## Expansion

*Derivation.* Item 1: the α carbon of each of the 19 amino acids other than glycine carries four different groups and has two configurations; glycine's carries two hydrogens and is not a chirality centre. Item 2: the non-glycine residues number $n-g$, each with two choices, giving $2^{\,n-g}$ patterns; the all-L pattern is one of them. Switching every entry twice gives the original pattern, and when $n-g\ge1$ it changes at least one entry, so it has no fixed point. Item 3: with $c=2$ centres the count is $2^2=4$, and the four split into two enantiomer pairs, one pair being threonine's L and D forms and the other the L and D forms of its diastereomer.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.1, "Structures of Amino Acids", <https://openstax.org/books/organic-chemistry/pages/26-1-structures-of-amino-acids>: "Except for glycine, H₂NCH₂CO₂H, the α carbons of amino acids are chirality centers. Two enantiomers of each are therefore possible, but nature uses only one to build proteins"; threonine, (2S,3R)-2-amino-3-hydroxybutanoic acid, has two chirality centers (Problem 26-3).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 1, "Amino Acids and the Role of pH", Section II.F, "Amino acid isomers".
