# Complexity of conforming refinement by bisection

Over a whole sequence of refinements by bisection, the elements added to keep the triangulations conforming do not inflate the total count of marked elements: the number of new elements is bounded by a constant times the number of marked ones.

In the setting of [conforming bisection refinements of $\mathcal{T}_0$](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), assume that the refinement edges of $\mathcal{T}_0$ satisfy condition (b) of Section 4 of Stevenson (2008), and that $\mathrm{REFINE}$ implements iterative or recursive bisection (§2.6 of Cascon, Kreuzer, Nochetto and Siebert). Then there is a constant $C_0 > 0$, depending only on $\mathcal{T}_0$ and $b$, such that every sequence $(\mathcal{T}_k)_{k \ge 0}$ starting at $\mathcal{T}_0$ with $\mathcal{T}_{k+1} = \mathrm{REFINE}(\mathcal{T}_k, \mathcal{M}_k)$ for some subsets $\mathcal{M}_k \subseteq \mathcal{T}_k$ satisfies

$$
\#\mathcal{T}_k - \#\mathcal{T}_0 \le C_0 \sum_{j=0}^{k-1} \#\mathcal{M}_j \qquad \text{for all } k \ge 1 .
$$

## Expansion

Before this node can be stated as a task, its hypotheses need the exact condition and completion procedure of Stevenson's paper on the completion of bisection partitions. A good expansion states the condition on the distribution of refinement edges of $\mathcal{T}_0$ (condition (b) of Section 4 of Stevenson's paper on the completion of bisection partitions) and the completion procedure $\mathrm{REFINE}$ exactly, as that paper does; states the case of one bisection per marked element (Binev, Dahmen and DeVore, Theorem 2.4, for $d = 2$; Stevenson, Theorem 6.1, for $d \ge 2$) on its own page; and derives the case of $b \ge 1$ bisections per marked element from it as Cascon, Kreuzer, Nochetto and Siebert do after their Lemma 2.3, by recording the $b$ bisections as $b$ single-bisection steps whose $j$-th marked set has at most $2^{j-1} \#\mathcal{M}_k$ elements, which gives at most $(2^b - 1) \#\mathcal{M}_k$ marked single bisections before conformity closure.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)

## Proof depends on

None.

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §2.6, Lemma 2.3 and the paragraph after it, which derive the lemma from Stevenson's Theorem 6.1 and credit the case $d = 2$ to Binev, Dahmen and DeVore, Theorem 2.4.
- R. Stevenson, The completion of locally refined simplicial partitions created by bisection, *Math. Comp.* 77 (2008), 227–241 (not read; unverified); Cascon, Kreuzer, Nochetto and Siebert cite its preprint version (Preprint 1336, Department of Mathematics, Utrecht University, 2005, corrected 2006) for Section 4, condition (b), and Theorem 6.1.
- P. Binev, W. Dahmen, and R. DeVore, Adaptive finite element methods with convergence rates, *Numer. Math.* 97 (2004), 219–268, Theorem 2.4 (not read; unverified).
- C. Carstensen, M. Feischl, M. Page, and D. Praetorius, Axioms of adaptivity, *Comput. Math. Appl.* 67 (2014), 1195–1253, <https://doi.org/10.1016/j.camwa.2013.12.003> (not read; unverified); arXiv version [arXiv:1312.1171v1](https://arxiv.org/abs/1312.1171v1), §2.4, estimate (2.9), and §2.5, p. 9, which take this closure estimate as a property of the mesh refinement and credit its proof to Binev, Dahmen and DeVore for $d = 2$ and to Stevenson (2008) for $d \ge 2$ under a labelling of the edges of $\mathcal{T}_0$.
