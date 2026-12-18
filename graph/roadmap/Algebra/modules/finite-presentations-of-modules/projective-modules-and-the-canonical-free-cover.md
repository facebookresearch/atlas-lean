# Projectivity via a section of the canonical free cover

Let $R$ be a semiring with identity, not necessarily commutative, and $P$ a left $R$-semimodule. Write $R^{(P)}$ for the free left semimodule on the underlying set of $P$. Its canonical linear map $\varepsilon:R^{(P)}\to P$ sends the basis vector indexed by $p$ to $p$. Projectivity of $P$ means that there exists an $R$-linear map $s:P\to R^{(P)}$ satisfying $\varepsilon(s(p))=p$ for every $p\in P$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (5.21), p. 27, and Theorem (5.23)(1)–(3) with its proof, pp. 27–28, for modules over commutative rings, formulated by lifting and splitting a free cover. The pinned definition uses the particular free cover indexed by all elements and permits semirings.
- The Stacks Project, [Commutative Algebra, Lemma 10.77.2 (Tag 05CF)](https://stacks.math.columbia.edu/tag/05CF), revision 58aa52616ac4dd2abbe09658e4f090f126371076, (1)–(2) and the first paragraph of the proof, for the free-summand description over a commutative ring.
- Mathlib: [Module.Projective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Projective.lean#L66 "Module.Projective").
