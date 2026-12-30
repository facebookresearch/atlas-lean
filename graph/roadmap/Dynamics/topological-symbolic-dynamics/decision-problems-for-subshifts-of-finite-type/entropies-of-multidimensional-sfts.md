# Entropies of multidimensional SFTs are exactly the right recursively enumerable reals, so some are not computable

For every dimension $d \ge 2$, the topological entropies of $\mathbb{Z}^d$ subshifts of finite type are exactly the nonnegative right recursively enumerable real numbers; consequently there are subshifts of finite type whose entropy cannot be computed.

Let $X \subseteq \Sigma^{\mathbb{Z}^d}$ be a [subshift of finite type](subshifts-of-finite-type-on-groups.md), and let $N_n(X)$ be the number of patterns on the cube $\{0, \ldots, n-1\}^d$ that occur in points of $X$. Its *topological entropy* is $h(X) = \lim_{n \to \infty} n^{-d} \log N_n(X)$. A real number $h$ is *computable* if an algorithm, given $n$, outputs a rational $r(n)$ with $|h - r(n)| < 1/n$, and *right recursively enumerable* (upper semi-computable) if an algorithm, given $n$, outputs rationals $r(n) \ge h$ with $r(n) \to h$; equivalently, $\{q \in \mathbb{Q} : q > h\}$ is a recursively enumerable set.

**Theorem (Hochman–Meyerovitch).** For $d \ge 2$ the class of entropies of $d$-dimensional subshifts of finite type is the class of nonnegative right recursively enumerable numbers (Theorem 1.1 of the source). Since there are right recursively enumerable numbers that are not computable, there are subshifts of finite type whose entropy cannot be computed effectively.

The same class of numbers arises for $d$-dimensional sofic shifts (Theorem 1.2), while the entropy of an irreducible SFT, one in which any two admissible patterns far enough apart extend to a common configuration, is computable (Theorem 1.3). In dimension one, entropies of SFTs are the nonnegative rational multiples of logarithms of Perron numbers (Lind), all computable.

## Depends on

- [Subshifts of finite type on a finitely generated group](subshifts-of-finite-type-on-groups.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Sofic subshifts on a finitely generated group](sofic-subshifts-on-groups.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Existential projection preserves recursive enumerability](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists.md)
- [Strictly ordered limits give an eventual strict inequality](../../../Topology/ordered-topological-spaces/eventually-lt.md)
- [Convergence of an order-reversing map to a greatest lower bound](../../../Topology/ordered-topological-spaces/tendsto-at-top-is-glb.md)

## Expansion

- Convergence of computable entropy upper bounds from locally admissible cube patterns.
- Hierarchical simulation and entropy realization for a nonnegative real given by a computable nonincreasing sequence of rational upper approximations.
- Existence of a nonnegative right recursively enumerable real that is not computable.

## Sources

- M. Hochman and T. Meyerovitch, "A characterization of the entropies of multidimensional shifts of finite type", Annals of Mathematics (2) 171 (2010), no. 3, 2011–2038, https://doi.org/10.4007/annals.2010.171.2011; read in arXiv:math/0703206v1 (Theorems 1.1, 1.2 and 1.3 and the remark between them in Section 1, and Theorem 3.1, of arXiv:math/0703206v1).
