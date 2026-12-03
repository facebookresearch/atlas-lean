# A-, B- and Z-DNA helix forms

A regular DNA double helix is described by its handedness and by the number of base pairs in one full turn. A-DNA and B-DNA are right-handed, with 11 and 10 base pairs per turn; Z-DNA is left-handed, with 12. The pitch of a helix is the number of base pairs per turn times the rise per base pair, and the twist per base pair is 360° divided by the number of base pairs per turn, negative for a left-handed helix.

**Definition.** A regular duplex helix has a sense $\varepsilon\in\{+1,-1\}$ ($+1$ right-handed, $-1$ left-handed), a number $n>0$ of base pairs per turn and a rise $h>0$ per base pair. Its *pitch* is $P=nh$, its *twist per base pair* is $\tau=\varepsilon\cdot360^\circ/n$, and a stretch of $N$ base pairs makes $\varepsilon N/n$ turns, counted positive for right-handed turns. The three forms are described by the following values.

| Form | Sense $\varepsilon$ | Base pairs per turn $n$ |
| --- | --- | --- |
| A-DNA | $+1$ | $11$ |
| B-DNA | $+1$ | $10$ |
| Z-DNA | $-1$ | $12$ |

**Statement.**

1. The twist per base pair is $\tau_{\mathrm A}=360^\circ/11\approx32.7^\circ$, $\tau_{\mathrm B}=36^\circ$ and $\tau_{\mathrm Z}=-30^\circ$.
2. A stretch of $N$ base pairs makes $N/11$, $N/10$ and $-N/12$ turns in the A, B and Z forms. In particular $110$ base pairs of A-DNA make $10$ turns, $120$ base pairs of B-DNA make $12$ turns and $120$ base pairs of Z-DNA make $-10$ turns.

## Context

Undergraduate biochemistry. The page records the idealized helix forms of a textbook table: handedness and the number of base pairs per turn are the same in the two cited tables. It does not say which form a given DNA adopts or under what conditions. The values are averages for idealized forms. Tables of measured structures print somewhat different rises and rotations (see the Expansion), and the helical repeat of B-DNA in solution is not a universal constant. The twist values in item 1 and the turn counts in item 2 are computed here from $n$ and $\varepsilon$; they are not quoted from the sources. The link between turns and the linking number of a closed circular DNA is on the [linking-number page](linking-number-of-closed-circular-dna.md); the [Watson–Crick and Hoogsteen pairing page](../../immune-and-nucleic-acid-engineering/nucleic-acid-therapeutics/watson-crick-and-hoogsteen-pairing.md) covers the base pairs themselves.

## Depends on

None.

## Proof depends on

None.

## Expansion

Items 1 and 2 follow from the definition: one turn is $n$ base pairs and $360^\circ$, so one base pair is $360^\circ/n$ of a turn, and $N$ base pairs are $N/n$ turns, with the sign of the sense.

*Rise and pitch.* The textbook table prints the rise per base pair as $0.34$ nm for B-DNA, $0.29$ nm for A-DNA and $0.37$ nm for Z-DNA, and the distance per complete turn as $3.4$, $3.2$ and $4.5$ nm. The products $nh$ are $10\cdot0.34=3.4$ nm, $11\cdot0.29=3.19$ nm and $12\cdot0.37=4.44$ nm, so the printed pitch agrees with $P=nh$ for B and A to the precision printed, and for Z it differs by $0.06$ nm. The Wikipedia table prints $0.26$ nm for A-DNA, $0.34$ nm for B-DNA and $0.37$ nm for Z-DNA, a rotation per base pair of $32.7^\circ$ for A-DNA and $34.3^\circ$ for B-DNA, and, for Z-DNA, $60^\circ$ per two-base-pair repeat. Its Z value agrees with item 1 in size ($60^\circ/2=30^\circ$ per base pair) and its A value with $360^\circ/11$, but its B value, $34.3^\circ$, is not $36^\circ$: the $360^\circ/n$ values are those of the idealized $n$, not measurements. The two tables agree on handedness and on base pairs per turn and differ in the rises and in the B-form rotation; the page therefore makes no claim about a particular rise.

## Sources

- T. A. Brown, *Genomes*, 2nd ed., Wiley-Liss / Garland Science, Oxford, 2002, Chapter 1 "The Human Genome", Table 1.1 "Features of different conformations of the DNA double helix" (NCBI Bookshelf NBK21134, <https://www.ncbi.nlm.nih.gov/books/NBK21134/table/A5274/>): right-handed B-DNA with 10 and A-DNA with 11 base pairs per complete turn, left-handed Z-DNA with 12; rise per base pair $0.34$, $0.29$ and $0.37$ nm and distance per turn $3.4$, $3.2$ and $4.5$ nm for B, A and Z.
- "A-DNA", Wikipedia, revision of 11 August 2026, <https://en.wikipedia.org/wiki/A-DNA>, section "Comparison geometries of the most common DNA forms": helix sense right-handed, right-handed and left-handed for A, B and Z, mean $11$, $10$ and $12$ base pairs per turn, rotation per base pair, rise per base pair and rise per turn as quoted in the Expansion.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 30, "DNA Structure, Replication, and Repair", Section II.B, "Double helix", subsection 3, "Structural forms".
