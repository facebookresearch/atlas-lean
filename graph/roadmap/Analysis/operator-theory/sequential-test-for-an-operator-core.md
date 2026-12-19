# Simultaneous approximation of a vector and its operator value

Let $A:\mathcal D(A)\to X$ be a closed linear operator on a Banach space $X$, so its graph is closed in $X\times X$. For a linear subspace $D\subseteq\mathcal D(A)$ the following are equivalent:

1. $D$ is a core for $A$: the closure of $\{(v,Av):v\in D\}$ in $X\times X$ is the graph of $A$.
2. For every $u\in\mathcal D(A)$ there is a sequence $(u_n)$ in $D$ such that $u_n\to u$ and $Au_n\to Au$ in the norm of $X$.

## Depends on

- [Submodule](../../Algebra/modules/submodule.md): a linear subspace over the scalar field.
- [Closure of a subset](../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Strongly continuous contraction semigroups, generators and cores](strongly-continuous-contraction-semigroups.md)
- [Normed vector space](../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../Topology/uniform-spaces/complete-space.md)
- [Closedness of a partial linear map](spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Closed set](../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Product topology](../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Detecting closure by sequences in a Fréchet–Urysohn space](sequences-detect-closure.md)
- [Pairing two limits along a common filter](pairing-convergent-functions.md)

## Sources

- C. Shalizi, [*Convergence of Feller Processes*](https://www.stat.cmu.edu/~cshalizi/754/2006/notes/lecture-15.pdf#page=3), Carnegie Mellon 36-754, Spring 2006, Lecture 15, §15.2, Definitions 167 and 168, p. 82 (closure of the restricted graph).
- C. Seifert, S. Trostorff and M. Waurick, [*Evolutionary Equations*](https://arxiv.org/pdf/2003.12403v1#page=18), 23rd Internet Seminar, final lecture notes dated 30 March 2020, arXiv:2003.12403v1, §2.1, pp. 12–14: Lemma 2.1.2 and its proof identify the graph-norm domain with the graph via $x\mapsto(x,Ax)$. The definition immediately before Proposition 2.1.4 on p. 14 compares the closures of the restricted and full graphs.
- M. Haase, [*Lectures on Functional Calculus*](https://www.math.uni-kiel.de/isem21/en/course/phase1/isem21-lectures-on-functional-calculus#page=265), 21st International Internet Seminar, Kiel University, final version of 19 March 2018, §A.4, pp. 255–257, especially p. 257, last paragraph before the algebra of linear relations (for a closed operator, equality with the closure of the restriction is equivalent to graph-norm density).
- B. Baeumer, M. Kovács, M. M. Meerschaert, R. L. Schilling and P. Straka, [*Reflected spectrally negative stable processes and their governing equations*](https://www.stt.msu.edu/~mcubed/ReflectedStable.pdf#page=3), Trans. Amer. Math. Soc. 368 (2016), p. 229, paragraph immediately before (2.5) (graph-norm density is equivalent to simultaneous approximation).
- Supplementary only (acceptance not verified): T. Masso-Rivetti, [*Semigroups of Contractions on Banach Spaces and Some Applications*](https://www3.nd.edu/~lnicolae/Tony_thesis.pdf), University of Notre Dame senior thesis (2024), §1.3, Definition 1.25, p. 19.

## Related topics

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
