# Converting B-DNA to Z-DNA at fixed linking number

If a stretch of $m$ base pairs of a closed circular B-DNA is converted to Z-DNA and nothing else changes, the twist of the molecule falls by $11m/60$ turns, because the stretch goes from $m/10$ right-handed turns to $m/12$ left-handed turns. With the linking number fixed, the writhe rises by the same amount.

**Setting.** A closed circular DNA with no strand breaks, so $\mathrm{Lk}$ is fixed and $\mathrm{Lk}=\mathrm{Tw}+\mathrm{Wr}$ as on the [linking-number page](linking-number-of-closed-circular-dna.md). A stretch of $m$ base pairs is in the B form and is converted to the Z form, with the numbers of base pairs per turn $10$ and $12$ and the senses right-handed and left-handed of the [helix forms page](a-b-and-z-dna-helix-forms.md). The idealized parameters are taken as exact. The rest of the molecule keeps its twist, and the junctions between the two forms and any change in the number of base pairs are ignored. This is bookkeeping for a stated model; it does not say that a given sequence converts, or under what conditions.

**Statement.**

1. The twist of the stretch changes by $\Delta\mathrm{Tw}=-\dfrac{m}{12}-\dfrac{m}{10}=-\dfrac{11m}{60}$ turns, that is, by $-66^\circ$ per base pair converted.
2. At fixed $\mathrm{Lk}$ the writhe changes by $\Delta\mathrm{Wr}=+\dfrac{11m}{60}$.
3. If $\mathrm{Wr}$ is unchanged instead, then $\mathrm{Lk}$ changes by $-11m/60$, which must be an integer.

For example, converting $m=60$ base pairs changes the twist of the stretch from $6$ turns to $-5$ turns, so $\Delta\mathrm{Tw}=-11$; at fixed $\mathrm{Lk}$ the writhe rises by $11$.

## Context

Undergraduate biochemistry. The page puts the two preceding pages together: a stretch of Z-DNA winds the other way, so converting it removes more twist than the stretch has turns. The page does not claim that Z-DNA forms in any cell, and the numbers are computed here from the idealized parameters, not quoted from a source.

## Depends on

- [A-, B- and Z-DNA helix forms](a-b-and-z-dna-helix-forms.md)
- [Linking number of a closed circular DNA](linking-number-of-closed-circular-dna.md)

## Proof depends on

- [A-, B- and Z-DNA helix forms](a-b-and-z-dna-helix-forms.md)
- [Linking number of a closed circular DNA](linking-number-of-closed-circular-dna.md)

## Expansion

*Proof.* By item 2 of the helix-forms page, $m$ base pairs make $m/10$ turns in the B form and $-m/12$ turns in the Z form. The change is $-m/12-m/10=-(5m+6m)/60=-11m/60$, which is item 1; in degrees, $-30^\circ-36^\circ=-66^\circ$ per base pair. Item 2 is item 2 of the linking-number page: $\Delta\mathrm{Lk}=0$ gives $\Delta\mathrm{Wr}=-\Delta\mathrm{Tw}$. Item 3: with $\Delta\mathrm{Wr}=0$, $\Delta\mathrm{Lk}=\Delta\mathrm{Tw}=-11m/60$, and $\mathrm{Lk}$ takes integer values. For $m=60$ the change is $-11$, an integer; for $m=10$ it is $-11/6$, so with $\mathrm{Wr}$ unchanged the molecule could not remain closed and unbroken.

## Sources

- T. A. Brown, *Genomes*, 2nd ed., Wiley-Liss / Garland Science, Oxford, 2002, Chapter 1 "The Human Genome", Table 1.1 (NCBI Bookshelf NBK21134, <https://www.ncbi.nlm.nih.gov/books/NBK21134/table/A5274/>): B-DNA right-handed with 10 and Z-DNA left-handed with 12 base pairs per complete turn.
- "A-DNA", Wikipedia, revision of 11 August 2026, <https://en.wikipedia.org/wiki/A-DNA>, section "Comparison geometries of the most common DNA forms": the same senses and the mean base pairs per turn.
- G. Witz and A. Stasiak, "DNA supercoiling and its role in DNA decatenation and unknotting", *Nucleic Acids Research* 38 (2010) 2119–2133, <https://doi.org/10.1093/nar/gkp1161>, open-access text read through Europe PMC (PMC2853108): the formula $\mathrm{Lk}=\mathrm{Tw}+\mathrm{Wr}$ and the constancy of $\mathrm{Lk}$ under continuous deformation of a closed molecule.
