# Gluing Puiseux sheets after a power substitution

Let $D=\{z:|z|<R\}$ with $R>0$, let $N=D\cap(-\infty,0]$, and consider a plane analytic curve given by holomorphic equations $f(z,w)=0$ with $w\in\mathbb C$. Suppose that over the slit disc $D\setminus N$, the solutions in $w$ have distinct holomorphic labels $\alpha_1,\ldots,\alpha_m$. Assume that at every nonzero point of the slit, continuation of $\alpha_j$ from the upper side across to the lower side agrees there with $\alpha_{\sigma(j)}$, for one permutation $\sigma$ of the labels.

Choose a positive integer $k$ with $\sigma^k=\mathrm{id}$. On the sector about the positive real axis start with $g(\xi)=\alpha_1(\xi^k)$. Moving counterclockwise, use $\alpha_{\sigma^s(1)}(\xi^k)$ on the $s$-th subsequent sector, whose edges are consecutive rays mapped to $N$ by $\xi\mapsto\xi^k$. These pieces continue across their edges to give a single-valued holomorphic $g$ on $0<|\xi|<R^{1/k}$, with $f(\xi^k,g(\xi))=0$.

## Depends on

- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md): crossing the slit refers to continuation of a holomorphic function element, not just agreement of limiting boundary values.
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md): the permutation acts on the finite list of distinct labels; its powers denote repeated composition.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the disc is centered at zero and the substituted disc is punctured at zero.

## Proof depends on

- [The order of a permutation of a finite set is the least common multiple of its cycle lengths](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/order-of-a-permutation-is-the-lcm-of-its-cycle-lengths.md): a positive power acting as the identity exists for any permutation of finitely many labels.
- [Multiplication in polar form](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): raising a point to the $k$-th power multiplies a continuous choice of angle by $k$. The slit therefore has $k$ inverse rays spaced by $2\pi/k$, each crossed from the upper to the lower side in the image during one positive turn.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): composing with the power map preserves holomorphy on each sector and on neighborhoods where a sheet continues across a nonzero point of the slit.
- [Direct analytic continuation on overlapping discs](direct-analytic-continuation.md): the crossing hypothesis gives the same holomorphic germ from the two adjacent sectors. At the last edge the continuation matches the initial germ since $\sigma^k(1)=1$; thus the sector formulas also agree across that edge.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=195), v4.5 (December 9, 2026), §6.7, proof of Theorem 6.7.6, printed p. 195, from the permutation of the sheets to the single-valued function on the punctured disc; Figure 6.9, p. 196.
