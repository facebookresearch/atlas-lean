# Counting the sequences and bonds of a linear peptide

A linear peptide of $n$ residues has $n-1$ peptide bonds, and making it from free amino acids releases $n-1$ water molecules. Because a peptide has a direction, from its N-terminus to its C-terminus, there are $20^n$ possible sequences of length $n$ from the 20 common amino acids; $k$ different amino acids used once each give $k!$ peptides, and a fixed composition gives a multinomial number of them.

**Setting.** An *alphabet* is a finite set $\mathcal A$ of $a\ge1$ amino acids; for the 20 common amino acids in proteins, $a=20$. A *linear peptide* of length $n\ge1$ is a sequence $(x_1,\dots,x_n)\in\mathcal A^n$, read from the N-terminal residue $x_1$, with its free amino group, to the C-terminal residue $x_n$, with its free carboxyl group. For each $i=1,\dots,n-1$, the carboxyl group of residue $i$ and the amino group of residue $i+1$ are joined by one peptide (amide) bond, formed in a dehydration reaction that releases one water molecule; there are no other bonds between residues. Two peptides are the same exactly when their sequences are equal, so Ala-Ser and Ser-Ala are different. The *composition* of a peptide is the number $m_c\ge0$ of times each $c\in\mathcal A$ occurs, with $\sum_c m_c=n$.

**Statement.**

1. A linear peptide of length $n$ has exactly $n-1$ peptide bonds, and making it from $n$ free amino acids releases exactly $n-1$ water molecules; its molecular formula is the sum of the formulas of its $n$ free amino acids minus $(n-1)\,\mathrm{H_2O}$.
2. There are exactly $a^n$ linear peptides of length $n$; for $a=20$ this is $20^n$, so $400$ dipeptides and $8000$ tripeptides.
3. If $k\le a$ different amino acids are each used exactly once, there are exactly $k!$ peptides: $2$ dipeptides from two amino acids and $6$ tripeptides from three.
4. The number of peptides with a given composition $(m_c)_{c\in\mathcal A}$ is the multinomial coefficient $n!/\prod_c m_c!$.

## Context

Protein chemistry. The first source notes that alanine and serine give two dipeptides, Ala-Ser and Ser-Ala, and that six tripeptides contain valine, tyrosine and glycine, which are items 3 for $k=2$ and $k=3$. Items 1–4 are counted here and are not quoted from the sources. The page counts linear chains of the common amino acids only: it leaves out cyclic peptides, disulfide bonds and other cross-links, the rare amino acids selenocysteine and pyrrolysine, and changes made to residues after the chain is built. It says nothing about which sequences fold or occur in nature.

## Expansion

*Derivation.* Item 1: the bonds are indexed by $i=1,\dots,n-1$, one for each pair of neighbouring residues, and each releases one water molecule, so the atoms of the $n$ free amino acids are those of the peptide plus $n-1$ water molecules. Item 2: a sequence in $\mathcal A^n$ is a choice of one of $a$ amino acids at each of $n$ positions. Item 3: such a peptide has length $k$ and is an ordering of the $k$ amino acids, and there are $k!$ orderings. Item 4: choose which $m_c$ of the $n$ positions hold each amino acid $c$; the number of ways is $n!/\prod_cm_c!$, the number of distinct arrangements of a multiset. Item 3 is item 4 with $m_c=1$ for the $k$ amino acids used.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.4, "Peptides and Proteins", <https://openstax.org/books/organic-chemistry/pages/26-4-peptides-and-proteins>: residues linked by amide (peptide) bonds from the carboxyl group of one to the amino group of the next; peptides written from the N-terminal to the C-terminal residue; two dipeptides, alanylserine and serylalanine, from alanine and serine; six isomeric tripeptides containing valine, tyrosine and glycine (Problem 26-8).
- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax (2018), Section 3.4, "Proteins", <https://openstax.org/books/biology-2e/pages/3-4-proteins>: the peptide bond forms in a dehydration reaction that releases a water molecule, and there are 20 common amino acids in proteins.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 2, "Protein Structure", Section II.A, "Peptide bond".
