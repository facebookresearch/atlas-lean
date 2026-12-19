# Dense range criterion for a core of a contraction semigroup generator

Let $(T(t))_{t\ge0}$ be a strongly continuous contraction semigroup on a real Banach space $X$. Write $A$ for its generator, with $Au$ the norm limit of $(T(t)u-u)/t$ as $t\downarrow0$ on the domain $\mathcal D(A)$ where this limit exists. Let $D\subseteq\mathcal D(A)$ be a linear subspace.

Then $D$ is a core for $A$ if and only if $D$ is norm dense in $X$ and, for some real $\lambda>0$,

$$
\overline{\{\lambda u-Au:u\in D\}}=X.
$$

The closure here is in the norm of $X$. Equivalently, one may require the range to be dense for every real $\lambda>0$. The core condition means that the graph of $A$ is the closure in $X\times X$ of the graph of its restriction to $D$.

## Depends on

- [Submodule](../../Algebra/modules/submodule.md): a linear subspace over the scalar field.
- [Closure of a subset](../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Strongly continuous contraction semigroups, generators and cores](strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Simultaneous approximation of a vector and its operator value](sequential-test-for-an-operator-core.md)
- [Necessity half of Hille-Yosida: generators of contraction semigroups are dissipative](../../Probability/markov-chains/markov-processes-from-transition-semigroups/necessity-half-of-hille-yosida-generators-of-con.md)
- [A continuous map sends the closure of a set into the closure of its image](../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-image-of-closure.md)
- [Detecting closure by sequences in a Fréchet–Urysohn space](sequences-detect-closure.md)
- [Distance bound for a continuous semilinear map](operator-norm-control-of-distances.md)
- [Pairing two limits along a common filter](pairing-convergent-functions.md)

## Sources

- L. D. Lemle and L. Wu, [*Unicité des pré-générateurs dans les espaces localement convexes*](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2009.10.001.pdf#page=2), C. R. Acad. Sci. Paris, Ser. I 347 (2009), Théorème 1.1(ii) and (iv), p. 1282 (dense $D$, with their $L=A$ and their operator on $D$ equal to $A|_D$).
- P. Patie and R. Sarkar, [*Weak similarity orbit of (log)-self-similar Markov semigroups on the Euclidean space*](https://arxiv.org/pdf/2301.06656v1#page=22), Proc. Lond. Math. Soc. 126 (2023), arXiv:2301.06656v1, p. 22, first two sentences of the proof of Lemma 3.12 (a core is dense and gives dense range for every positive parameter).
- L. D. Lemle and L. Wu, [*Uniqueness of a pre-generator for $C_0$-semigroup on a general locally convex vector space*](https://arxiv.org/pdf/0712.2406v1#page=4), arXiv:0712.2406v1 (2007), §1, p. 2, condition (iv), and Theorem 1.1(ii) and (iv), p. 4 (supplementary formulation with some $\lambda>\omega$; here $\omega=0$).
- Supplementary only (acceptance not verified): T. Masso-Rivetti, [*Semigroups of Contractions on Banach Spaces and Some Applications*](https://www3.nd.edu/~lnicolae/Tony_thesis.pdf), University of Notre Dame senior thesis (2024), §1.3, Proposition 1.22, p. 18, and Definition 1.25 and Corollary 1.26, p. 19.
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Chapter 1, §3 (not read; unverified).
