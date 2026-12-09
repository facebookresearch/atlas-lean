# Critical two-point boundedness and a coupled nonuniqueness interval, as a statement

Let $G$ be an infinite connected locally finite labelled bond graph with finitely many vertex orbits under incidence-preserving automorphisms. Assume its vertex expansion $\inf_{A\ne\varnothing}|\partial_V A|/|A|$ over finite sets is positive, where $\partial_V A$ comprises neighbors outside $A$. Under the independent retention law $P_p$, write $\tau_p(x,y)=P_p(x\leftrightarrow y)$. Put $p_c=\inf\{p:P_p(\text{some infinite cluster})>0\}$, $p_u=\inf\{p:P_p(\text{exactly one infinite cluster})=1\}$, and $p_2=\sup\{p:\tau_p\text{ is the matrix of a bounded complex operator on }\ell^2(V)\}$. Write $N(p)$ for the extended nonnegative infimum of norms of operators with this matrix (infinity when there is no such operator).

This is the statement that $\sup_{p<p_c}N(p)=N(p_c)<\infty$ and $p_c<p_2\le p_u$. Also there exist $p_c<p_1<p_2'<1$ such that almost surely over one draw of independent uniform $[0,1]$ labels on all bonds, the graphs of bonds with label $\le p$ have infinitely many distinct infinite clusters simultaneously for all $p\in[p_1,p_2']$. The interval endpoint $p_2'$ is not defined to be the operator threshold $p_2$.

Duminil-Copin (2019) states the Benjamini–Schramm "$p_c < p_u$ conjecture" for Cayley graphs of finitely generated infinite groups, $p_c<p_u$ if and only if the group is non-amenable (Proc. ICM 2018, Conjecture 2). Hutchcroft (2019) proved $p_c<p_u$ for every nonamenable, Gromov hyperbolic, quasi-transitive graph, "verifying a well-known conjecture of Benjamini and Schramm (1996) under the additional assumption of hyperbolicity" (Geom. Funct. Anal. 29 (2019), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Nonuniqueness of percolation on nonamenable quasi-transitive graphs" (OpenAI Math Release preprint OAI:Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026, September 24, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

**Conventions.** Use the labelled-bond law, the origin-free cluster events, the two-point matrix on complex $\ell^2$, and a common label coupling. An almost-sure event for each fixed $p$ alone does not yield the asserted simultaneous event.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Expansion

First establish measurable joint labels and uniqueness of the bounded operator with given columns. Separate boundedness and the from-below norm identity, the threshold comparisons, and the interval event. Preserve distinct bonds in the operator and cluster calculations.

## Sources

- [Comparator statement: `OAI.Percolation.BenjaminiSchramm.full_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.lean#L216-L220), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/214.md)
- H. Duminil-Copin, "Sixty years of percolation", *Proceedings of the International Congress of Mathematicians (ICM 2018)* (2019), 2829–2856, <https://doi.org/10.1142/9789813272880_0162>: Sections 1.2 and 1.3.1, Conjectures 1 and 2; read in [arXiv:1712.04651v1](https://arxiv.org/abs/1712.04651v1).
- T. Hutchcroft, "Percolation on hyperbolic graphs", *Geometric and Functional Analysis* 29 (2019), 766–810, <https://doi.org/10.1007/s00039-019-00498-0>: abstract; read in [arXiv:1804.10191v3](https://arxiv.org/abs/1804.10191v3).
- OpenAI, "Nonuniqueness of percolation on nonamenable quasi-transitive graphs", OpenAI Math Release preprint OAI:Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026, September 24, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026/paper.pdf>. The source is a preprint; no published version is listed.
