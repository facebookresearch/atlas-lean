# Position-weighted complementarity score for miRNA-target duplexes

Let $H$ be a finite list of hits and $R$ a proposed list of reported hits. Transcript and microRNA identifiers belong to arbitrary sets with decidable equality. Each hit $h$ records a reference species (human or zebrafish), a transcript, a microRNA, a nonnegative integer position on the transcript, an integer score $S_h$, a rational duplex formation energy $\Delta G_h$ in kcal/mol and a list of counterpart observations. Supply a strand for each microRNA and a target segment for each hit, both finite sequences over A, C, G, U written from the $5'$ to the $3'$ end. Formation energies relative to the completely dissociated state and counterpart observations are inputs.

The **position-weighted complementarity condition** holds exactly when the following requirements are met.

**Scoring.** For every $h$ in $H$, reverse its target segment without complementing it. Number the whole microRNA strand and the reversed target separately from 1. A local alignment spells a contiguous interval of each sequence in order, allowing gaps on either side but no column with two gaps. Sequences and intervals may be empty. For a paired column at the original microRNA position $p$, the score is $w_p b$, where

- $b$ is $5$ for A:U or G:C, $2$ for G:U (in either order for all three pairs), and $-3$ otherwise;
- $w_p$ is $2$ for $1 \le p \le 11$ and $1$ elsewhere.

Each maximal run of $k \ge 1$ gaps on the same side contributes $-8-2(k-1)$, independently of position. The alignment score is the sum of the paired-column and gap-run contributions, with score zero for the empty alignment. The recorded $S_h$ must be the attained maximum over all such alignments.

**Retention.** A score $S$ and formation energy $\Delta G$ pass the candidate test if and only if $S > 90$ and $\Delta G < -17$ kcal/mol. Each observation supplies a species pair (human–mouse, human–rat or zebrafish–fugu), an orthology flag for the two untranslated regions, the reference and counterpart positions in their alignment, counts $i$ of identical and $n$ of compared residues, and the counterpart's own integer score and rational formation energy in kcal/mol. Positions and counts are nonnegative integers.

A hit $h$ in $H$ is retained if and only if its score and energy pass the candidate test and at least one observation in its list meets all three conditions:

- The comparison is human–mouse or human–rat for a human reference, or zebrafish–fugu for a zebrafish reference.
- The counterpart passes the candidate test, the regions are marked orthologous and the two alignment columns differ by at most 10.
- $0 < n$ and $i \le n$, with $i/n$ at least $90\%$ for either human comparison and at least $70\%$ for zebrafish–fugu.

**Reporting.** Rank hits by decreasing score, then increasing formation energy, with equal rank for equal values of both keys. Two hits compete exactly when they have the same reference species and transcript, different microRNA identifiers and transcript positions at most 25 nucleotides apart. The report $R$ must satisfy all three conditions:

- It is a subsequence of the retained hits of $H$ sorted by rank, preserving input order for ties. Each earlier entry of $R$ ranks at least as high as each later entry.
- No two entries of $R$ compete.
- For every retained hit in $H$, either that hit occurs in $R$ or a competitor of at least its rank occurs in $R$.

Lists may be empty and may contain repeated hits. The last condition tests membership, not the number of occurrences. No further rule selects a winner in a tie or among overlapping neighbourhoods.

## Remarks

**The source's claims beyond the statement above.** John et al. (2004), Materials and Methods, "miRNA target prediction": the complementarity scores of positions 1–11, counted from the 5′ end of the miRNA, were scaled by 2.0 to reflect, roughly, the 5′–3′ asymmetry seen in experiments; so, for example, a G:C or A:T pair raised the match score by 10 at those positions. Introduction, "The Mechanism of miRNA Action", point (2) on G:U wobbles: wobble pairs are rarer at the 5′ end of miRNA:mRNA duplexes, and recent work (Doench and Sharp 2004) finds G:U pairing penalised more heavily than usual thermodynamic estimates would give.

John et al. (2004), Materials and Methods, "Randomized trials": each miRNA was shuffled by 1,000 random swaps of two of its bases.

## Sources

- B. John, A. J. Enright, A. Aravin, T. Tuschl, C. Sander, D. S. Marks, "Human MicroRNA targets", PLoS Biology 2(11) (2004) e363, Introduction, "The Mechanism of miRNA Action"; Materials and Methods, "miRNA target prediction" and "Randomized trials", <https://doi.org/10.1371/journal.pbio.0020363> (PMC521178).
