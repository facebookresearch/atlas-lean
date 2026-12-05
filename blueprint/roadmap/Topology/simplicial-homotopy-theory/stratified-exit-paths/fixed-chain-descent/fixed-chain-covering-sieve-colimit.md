# Fixed-chain colimits over covering sieves

Let $X\to P$ be a conically stratified paracompact Hausdorff space, let $U\in\mathcal B(X)$, and let $R$ be a small covering sieve on $U$ in the open $F_\sigma$ basis site. Regard $R$ as the poset of members $W\subseteq U$ of the sieve, ordered by inclusion. For each chain $\mathbf a=(a_0\leq\cdots\leq a_n)$ in $P$, the canonical map of spaces

$$\operatorname*{colim}_{W\in N(R)} D_W(\mathbf a)\longrightarrow D_U(\mathbf a)$$

is an equivalence. Its transition maps are induced by inclusions of opens. The colimit is in spaces for one fixed label chain, not in $\mathrm{Cat}_\infty$.

## Depends on

- [Fixed-chain exit simplex space](fixed-chain-space.md)
- [Conical stratification](../conical-stratification.md)
- [The open Fσ basis site](../exit-section-comparison/open-fsigma-basis-site.md)

## Proof

The restricted opens $W_{a_0}$ for $W\in R$ cover $U_{a_0}$. For the ordinary open-cover homotopy-colimit calculation, index by nonempty finite subsets $T\subseteq R$, ordered by reverse inclusion, and send $T$ to the intersection of its members. These intersections lie in $R$ by finite intersections in the basis and downward closure of the sieve. The index functor to $R$ is final: for $W\in R$, the comma category of arrows from $W$ to an intersection consists of nonempty finite subsets of the family of members containing $W$. That family contains $W$, and taking finite unions gives common refinements, so its reverse-inclusion poset has contractible nerve. The ordinary finite-intersection open-cover homotopy colimit on the stratum therefore gives

$$\operatorname*{colim}_{W\in N(R)}\operatorname{Sing}(W_{a_0})\simeq \operatorname{Sing}(U_{a_0}).$$

Here one passes from the homotopy colimit of topological spaces to the associated colimit of their homotopy types. If $R$ is empty, then $U$ is empty and the claim follows directly.

The initial-vertex homotopy pullback describes the diagram $D_W(\mathbf a)$ as the pullback of this ordinary singular diagram along $D_U(\mathbf a)\to\operatorname{Sing}(U_{a_0})$. Colimits of spaces are universal, i.e. they are preserved by such base change in slices. Applying base change to the augmented stratum colimit yields the exact comparison asserted above.

## Proof depends on

- [Open base change for fixed-chain exit spaces](fixed-chain-open-base-change.md)

## Sources

- Daniel Dugger and Daniel C. Isaksen, [*Topological hypercovers and $\mathbb A^1$-realizations*](https://doi.org/10.1007/s00209-003-0607-y), Math. Z. 246 (2004), 667–689; [checked author version](https://arxiv.org/pdf/math/0111287v1), Proposition 3.2, for the ordinary homotopy colimit of the diagram of nonempty finite intersections. Only open covers, not the hypercover theorem, are used here.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Theorems 4.1.3.1 and 6.1.0.6, for finality and universality of colimits in spaces.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, proof of Theorem A.7.1, p. 1443, for the fixed-chain step, and Lemma A.9.5 for the covering-sieve indexing. This result alone does not recover the target colimit of exit categories or assert presheaf descent.
