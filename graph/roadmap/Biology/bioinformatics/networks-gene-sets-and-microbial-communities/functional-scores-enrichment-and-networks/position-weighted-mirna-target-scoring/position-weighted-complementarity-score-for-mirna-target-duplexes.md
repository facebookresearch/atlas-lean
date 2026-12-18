# Position-weighted complementarity score for miRNA-target duplexes

Let a mature microRNA $m = m_1 m_2 \cdots m_L$ be indexed from its $5'$ end and let $u$ be a candidate target sequence (a $3'$ untranslated region). A *duplex alignment* $A$ is a local alignment of $m$ against the reverse complement orientation of $u$, that is an antiparallel double-stranded pairing, with gaps allowed in either strand. Score an aligned residue pair involving position $p$ of the microRNA by

$$\sigma(p, \text{pair}) = w_p \cdot \begin{cases} +5, & \text{Watson-Crick pair (G:C or A:U)},\\ +2, & \text{G:U wobble pair},\\ -3, & \text{mismatch},\end{cases} \qquad w_p = \begin{cases} 2, & 1 \le p \le 11,\\ 1, & p > 11,\end{cases}$$

and charge affine gap costs with opening $-8$ and elongation $-2$. The alignment score is

$$S(A) = \sum_{(p,q) \in A_{\mathrm{pairs}}} \sigma(p, \text{pair}(p,q)) \; - \; \sum_{\text{gap runs } r} \bigl(8 + 2(\lvert r \rvert - 1)\bigr),$$

and the site score is $S = \max_A S(A)$, computed by dynamic programming over local alignments. Let $\Delta G$ be the free energy of formation of the duplex of the aligned segments from the completely dissociated state. A position of $u$ is a *candidate target site* when

$$S > 90 \quad \text{and} \quad \Delta G < -17 \ \mathrm{kcal/mol}.$$

Candidate sites are retained as predicted targets only if they are conserved: the site must occur in the aligned untranslated regions of orthologous genes at positions differing by at most $10$ residues, with sequence identity at least $90\%$ between human and mouse or rat, and at least $70\%$ between the two fish genomes compared. Sites are ranked by $S$, with $\Delta G$ as secondary key, and among microRNAs hitting the same site (or within $25$ nucleotides of it) only the highest-scoring, lowest-energy one is reported.

## Depends on

- [The table computes the optimal local alignment score](../../../sequence-alignment/smith-waterman-local-alignment/sw-tab-eq-local-score.md)
- [Affine-gap alignment score](../../../sequence-alignment/gotoh-affine-gap-alignment/affine-score.md)

## Remarks

**The source's claims beyond the statement above.** John et al. (2004), Materials and Methods, "miRNA target prediction": the complementarity scores of positions 1–11, counted from the 5′ end of the miRNA, were scaled by 2.0 to reflect, roughly, the 5′–3′ asymmetry seen in experiments; so, for example, a G:C or A:T pair raised the match score by 10 at those positions. Introduction, "The Mechanism of miRNA Action", point (2) on G:U wobbles: wobble pairs are rarer at the 5′ end of miRNA:mRNA duplexes, and recent work (Doench and Sharp 2004) finds G:U pairing penalised more heavily than usual thermodynamic estimates would give.

John et al. (2004), Materials and Methods, "Randomized trials": each miRNA was shuffled by 1,000 random swaps of two of its bases.

## Sources

- B. John, A. J. Enright, A. Aravin, T. Tuschl, C. Sander, D. S. Marks, "Human MicroRNA targets", PLoS Biology 2(11) (2004) e363, Introduction, "The Mechanism of miRNA Action"; Materials and Methods, "miRNA target prediction" and "Randomized trials", <https://doi.org/10.1371/journal.pbio.0020363> (PMC521178).
