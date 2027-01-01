# Conditional QTL genotype probabilities in a backcross

In a backcross of an $F_1$ hybrid of inbred lines $A$ and $B$ to line $A$, write $0$ for genotype $AA$ and $1$ for $AB$. Let $M_1,G,M_2$ be these genotypes at a left marker, a quantitative trait locus (QTL) and a right marker, in that order. Both markers are codominant and observed without error.

Assume the first state is uniform and the state switches independently in the two intervals with respective probabilities $r_1,r_2\in[0,1/2]$, independently of the first state. Write $r_{12}=r_1+r_2-2r_1r_2$ for the recombination fraction between the markers.

For $a,b\in\{0,1\}$ with $\Pr(M_1=a,M_2=b)>0$, put $p_g=\Pr(G=g\mid M_1=a,M_2=b)$ for $g\in\{0,1\}$. The probabilities of matching and differing from the left marker, respectively, are

$$(p_a,p_{1-a})=
\begin{cases}
\displaystyle\frac{1}{1-r_{12}}\big((1-r_1)(1-r_2),\,r_1r_2\big) & a=b,\\[6pt]
\displaystyle\frac{1}{r_{12}}\big((1-r_1)r_2,\,r_1(1-r_2)\big) & a\ne b.
\end{cases}$$

## Depends on

- [Inheritance weights under independent switches](../../population-genetics/wright-fisher-markov-chain/gaussian-process-approximation-of-multi-locus-wright-fisher-time-series/inheritance-weight.md)
- [Recombination fraction between two loci](../../population-genetics/wright-fisher-markov-chain/gaussian-process-approximation-of-multi-locus-wright-fisher-time-series/pair-recombination.md)

## Proof depends on

- [Recombination across consecutive intervals](recombination-across-intervals.md)
- [Forward–backward marginals](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/sum-ite-path-weight-mul-div.md)

## Sources

- K. W. Broman, *Review of statistical methods for QTL mapping in experimental crosses*, Lab Animal 30(7) (2001), 44–52, “Experimental Crosses”, pp. 44–45, Fig. 1 (backcross genotypes).
- K. W. Broman and S. Sen, *A Guide to QTL Mapping with R/qtl*, Springer (2009), §4.2.1, pp. 80–81, Table 4.1 (conditional probabilities). DOI 10.1007/978-0-387-92125-9.
