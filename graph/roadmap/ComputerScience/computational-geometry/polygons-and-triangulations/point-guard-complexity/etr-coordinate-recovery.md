# Recovering ETR coordinates from a bounded system

Let $\Phi$ be a quantifier-free formula over the ordered real field in variables $x_1,\ldots,x_n$. There exist an ETR-INV system $\Psi$ in variables $y_1,\ldots,y_m$, with $m\ge n$, and rational constants $c_i,d_i$ with $c_i>0$ for $1\le i\le n$, with the following properties. The two systems are equisatisfiable. For every solution $y$ of $\Psi$, there is a solution $x$ of $\Phi$ such that $y_i=c_ix_i+d_i$ for every $1\le i\le n$.

## Proof idea

The positive scale comes from the construction: the bounded system represents an original coordinate $x_i$ by $\varepsilon x_i$, with $\varepsilon=2^{-2^k}>0$ for the integer $k$ chosen in the reduction. The next substitution translates this value by $7/8$, and the inversion equations retain that translated variable. Thus the represented coordinate is $\varepsilon x_i+7/8$, with nonzero rational coefficient of $x_i$.

## Depends on

- [The existential theory of the reals as a decision problem](existential-theory-of-the-reals.md)
- [ETR-INV: addition and inversion on a bounded interval](etr-inv.md)

## Proof depends on

- [The arithmetic reductions from ETR to ETR-INV](bounded-arithmetic-reductions.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, §4, Lemma 19 (coordinate recovery) and the proof of Theorem 16 (the substitutions for the intervals $[-1/8,1/8]$ and $[1/2,2]$). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), §3, Lemma 10 and the proof of Theorem 7, pp. 12–14.
