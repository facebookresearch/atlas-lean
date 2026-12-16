# Sufficient read length for metagenome identifiability

Let
$(M_n, N_n, L_n, P_n)$ be a sequence of metagenomic problems: $M_n$ genomes of length $N_n$ with
letter laws `p n : Fin (M n) → PMF A` on a finite alphabet, read length $L_n \le N_n$, and sample
law `sampleLaw (N n) (p n)`. Suppose $N_n \to \infty$, there is $H_* > 0$ with
$H_2(p^m_n) \ge H_*$ for all $n$ and all genomes $m$, and there is $\epsilon > 0$ such that
$L_n \ge \frac{2(1+\epsilon)}{H_*} \log(M_n N_n)$ for all large $n$. Then the probability that
the sample is identifiable from its length-$L_n$ reads tends to one.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Theorem 1 (Section 2.2), with the proof of Section 4 (Lemmas 4.1 and 4.2).
