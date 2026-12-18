# Necessary read length for metagenome identifiability

Let $(M_n, N_n, L_n, P_n)$ be a
sequence of metagenomic problems: $M_n$ genomes of length $N_n$ with letter laws
`p n : Fin (M n) → PMF A` on a finite alphabet, read length $L_n$, and sample law
`sampleLaw (N n) (p n)`. Suppose that $M_n \ge 2$ for all $n$, that $N_n \to \infty$, that
$\log(M_n)/N_n \to 0$, that there are $F_*, F^* \in (0, \infty)$ with
$F_* \le F(p^m_n, p^{m'}_n) \le F^*$ for all $n$ and all genomes $m, m'$, that there is
$\delta \in (0, 1)$ with $L_n \le \delta N_n$ for all large $n$, and that, with
$C = \min\{1/F^*, 1/(2F^* - F_*)\}$, there is $\epsilon > 0$ such that
$L_n \le C(1-\epsilon)\log(M_n N_n)$ for all large $n$. Then the probability that the sample is
identifiable from its length-$L_n$ reads tends to zero.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Theorem 2 (Section 2.3), with the proof of Section 5 (Lemmas 3.4, 3.5 and 5.1 to 5.4).
