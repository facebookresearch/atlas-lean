# Siegmund-Yakir approximate p-values for gapped local alignments

For gapped local alignments of random sequences with a gap-opening penalty that grows logarithmically with the threshold, the number of high-scoring alignments is asymptotically Poisson, which yields a Gumbel-type approximation for the tail of the optimal score.

Let $X_1,\dots,X_m$ and $Y_1,\dots,Y_n$ be independent i.i.d. sequences over a finite alphabet with letter laws $\mu$ and $\nu$, and let $s$ be a substitution score with $\mathbb E\,s(X,Y)<0$ and $\mathbb P(s(X,Y)>0)>0$, non-lattice. Following Section 2 of the source, a local alignment is an increasing sequence of matched pairs $(i_1,j_1),\dots,(i_r,j_r)$ such that between consecutive matched pairs letters are skipped in at most one of the two sequences; its score is $\sum_t s(X_{i_t},Y_{j_t})-\Delta\cdot(\text{number of gaps})-\delta\cdot(\text{number of skipped letters})$, with gap-opening penalty $\Delta$ and fixed extension cost $\delta>0$. Let $M_{m,n}$ be the maximal local alignment score and $\theta^\ast>0$ the root of $\mathbb E\,e^{\theta s(X,Y)}=1$. Put $Q_0=\mu\otimes\nu$, $Q_1=\zeta$ with $\zeta(x,y)=\mu(x)\nu(y)e^{\theta^\ast s(x,y)}$, and $Q_{ij}=(Q_i)_X\otimes(Q_j)_Y$ for $i,j\in\{0,1\}$, the product of the $X$-marginal of $Q_i$ and the $Y$-marginal of $Q_j$. Assume Eq. (1) of the correction: $\mathbb E_{Q_1}s-\mathbb E_{Q_{ij}}s>0$ for every $i,j\in\{0,1\}$. Define the shared-letter joint log moment generating functions $\psi_X(\theta,\eta)=\log\mathbb E\,e^{\theta s(X,Y_1)+\eta s(X,Y_2)}$, with one $X$ shared and $Y_1,Y_2$ independent, and $\psi_Y(\theta,\eta)=\log\mathbb E\,e^{\theta s(X_1,Y)+\eta s(X_2,Y)}$, with one $Y$ shared and $X_1,X_2$ independent; assume $\mathbb E_{Q_{10}}s<0$ and $\mathbb E_{Q_{01}}s<0$, which are the slopes of $\eta\mapsto\psi_X(\theta^\ast,\eta)$ and $\eta\mapsto\psi_Y(\theta^\ast,\eta)$ at $\eta=0$, and let $\eta_X,\eta_Y$ be the positive roots of $\psi_X(\theta^\ast,\eta)=0$ and $\psi_Y(\theta^\ast,\eta)=0$, assumed to exist. Let $a\to\infty$ with $\theta^\ast\Delta=\log a+C$ for a constant $C$, $\min(m,n)/a\to\infty$, $mn\,e^{-a}\to\kappa\in(0,\infty)$, and

$$
\limsup\frac{\log n}{a}<\min\Big(1,\frac{\eta_X}{\theta^\ast}\Big),\qquad \limsup\frac{\log m}{a}<\min\Big(1,\frac{\eta_Y}{\theta^\ast}\Big).
$$

Let $Q_{m,n,a}$ denote the right-hand side of Eq. (4) of the source, which contains the factor $mn\,e^{-a}$.

**Theorem (Siegmund–Yakir, 2000).** Under the hypotheses above (Theorem 3 of the source, as corrected in 2003, together with the assumptions it inherits from corrected Theorem 2), as $a\to\infty$

$$
\mathbb P\big(\theta^\ast M_{m,n}\ge a\big)=1-\exp\big(-Q_{m,n,a}\big)+o(1).
$$

Heuristically, the length conditions keep pairs of high-scoring alignments that share letters of one sequence rare compared with the $mn\,e^{-a}$ expected exceedances; the corrected proof establishes this through the overlap and extension estimates of the source, after which the count of declumped local-maximum indicators exceeding $a$ is approximately Poisson with mean $Q_{m,n,a}$. The growing gap-opening penalty makes gapped alignments rare enough for this extension of ungapped Karlin–Altschul theory; fixed gap-opening penalties are not covered in general.

## Depends on

- [Existence and uniqueness of the Karlin–Altschul parameter](../../motifs-and-regulatory-genomics/position-weight-matrices/exists-unique-pair-mgf-eq-one.md)

## Proof depends on

- [Linear–logarithmic phase transition for local alignment scores](../../../../Probability/laws-of-large-numbers/longest-matching-subsequences/linear-log-phase-transition-for-local-alignment-scores-with-mismatches.md)
- [Existence and uniqueness of the Karlin–Altschul parameter](../../motifs-and-regulatory-genomics/position-weight-matrices/exists-unique-pair-mgf-eq-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gapped local alignment with growing gap-opening penalty, the ungapped parameter theta*, and the shared-letter joint log moment generating functions psi_X, psi_Y.
2. Control of letter-sharing pairs of exceedances via the roots eta_X, eta_Y and the length conditions.
3. Poisson approximation with the Eq. (4) intensity Q_{m,n,a} and the tail approximation; normalized coefficient q = Q_{m,n,a}/(mn e^{-a}).

## Sources

- [D. Siegmund and B. Yakir, *Approximate $p$-values for local sequence alignments*, The Annals of Statistics (2000)](https://doi.org/10.1214/aos/1015951993)
- D. Siegmund and B. Yakir, *Correction: Approximate p-values for local sequence alignments*, The Annals of Statistics 31 (2003).
