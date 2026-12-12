# Shenoy-Shafer: local computation is exact for valuation algebras on join trees

Local message passing on a join tree returns exact marginals for any valuations whose combination and marginalization obey the Shenoy–Shafer axioms with neutral elements, covering probability tables and belief functions alike.

**Theorem (Shenoy–Shafer local computation).** Let $V$ be a finite set and let $\Phi=\bigcup_{D\subseteq V}\Phi_D$ be valuations, each $\phi\in\Phi_D$ having domain $d(\phi)=D$, with combination $\otimes:\Phi_D\times\Phi_E\to\Phi_{D\cup E}$ and marginalization $\phi\mapsto\phi^{\downarrow U}\in\Phi_U$ for $U\subseteq d(\phi)$. Assume: (A1) combination is commutative and associative; (A2) $(\phi^{\downarrow U})^{\downarrow W}=\phi^{\downarrow W}$ and $\phi^{\downarrow d(\phi)}=\phi$; (A3) $(\phi\otimes\psi)^{\downarrow d(\phi)}=\phi\otimes\psi^{\downarrow d(\phi)\cap d(\psi)}$; (A4) for every $D$ there is a neutral valuation $e_D\in\Phi_D$ with $\phi\otimes e_D=\phi$ whenever $D\subseteq d(\phi)$ and $e_D\otimes e_E=e_{D\cup E}$. Let $T$ be a join tree whose nodes $i$ carry domains $D_i$ with the running-intersection property, and assign each of $\phi_1,\dots,\phi_r$ to a node $i$ with $d(\phi_j)\subseteq D_i$. Put $\psi_i=e_{D_i}\otimes\bigotimes_{j\text{ assigned to }i}\phi_j\in\Phi_{D_i}$ (so $\psi_i=e_{D_i}$ if nothing is assigned) and define messages along edges by

$$
\mu_{i\to j}=\Big(\psi_i\otimes\bigotimes_{k\in N(i)\setminus\{j\}}\mu_{k\to i}\Big)^{\downarrow D_i\cap D_j},
$$

computed once in each direction. Then for every node $i$,

$$
\Big(e_{\bigcup_lD_l}\otimes\bigotimes_{j=1}^{r}\phi_j\Big)^{\downarrow D_i}=\psi_i\otimes\bigotimes_{k\in N(i)}\mu_{k\to i}.
$$

## Expansion

The distributivity axiom lets one marginalize out variables private to a leaf before combining, and running intersection guarantees each eliminated variable occurs only in that leaf; neutral elements give every node a valuation on its full domain, so each marginalization is to a subset of the domain. Induction on the number of nodes gives the marginal at a root, and the two-pass schedule gives all nodes. A good expansion adds pages for valuation algebras with neutral elements, join trees and the generic elimination lemma, instantiated for nonnegative tables and for belief functions.

## Depends on

- [Bucket elimination over a commutative semiring](../../probabilistic-graphical-models/bucket-elimination-over-a-commutative-semiring.md)
- [Variable elimination is exact](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq.md)

## Proof depends on

- [Bucket elimination over a commutative semiring](../../probabilistic-graphical-models/bucket-elimination-over-a-commutative-semiring.md)
- [Variable elimination is exact](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq.md)
- [A graph has a junction tree of its maximal cliques if and only if it is chordal](../graphoid-axioms-and-decomposable-models/junction-trees-exist-exactly-for-chordal-graphs.md)

## Sources

- P. P. Shenoy, G. Shafer, *Axioms for probability and belief-function propagation*, Uncertainty in Artificial Intelligence 4, Machine Intelligence and Pattern Recognition 9, North-Holland, pp. 169-198, 1990. Sections 2-4 (axioms and the propagation theorem). <https://doi.org/10.1016/B978-0-444-88650-7.50019-6>
- J. Kohlas, *Information Algebras: Generic Structures for Inference*, Discrete Mathematics and Theoretical Computer Science, Springer, 2003. Chapter 4 (local computation). <https://doi.org/10.1007/978-1-4471-0009-6>
