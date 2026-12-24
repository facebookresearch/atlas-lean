# A plurisubharmonic maximum on an irreducible analytic subvariety

Let $U\subseteq\mathbb C^n$ be open, let $X$ be an irreducible complex analytic subvariety of $U$, and let $u:U\to\mathbb R\cup\{-\infty\}$ be plurisubharmonic. If $u(p)\ge u(x)$ for some $p\in X$ and every $x\in X$, then $u(x)=u(p)$ for every $x\in X$. The maximum is on $X$, not necessarily on $U$, and $p$ may be singular.

## Depends on

- [Is Analytic Set](../../../AlgebraicGeometry/hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/is-analytic-set.md) and [Irreducible Analytic](../../../AlgebraicGeometry/hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/irreducible-analytic.md): applied with the charted space taken to be $U$, they give an irreducible analytic subvariety of $U$. $X$ is relatively closed in $U$ and near each point is the common zero set of finitely many holomorphic functions. Irreducibility is global: $X$ is not the union of two analytic subvarieties of $U$ each properly contained in $X$ (Lebl, Definition 6.7.1, p. 193). No local irreducibility at $p$ is required.
- [Is Plurisubharmonic](../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): the linked notion gives the complex-line test for continuous functions. Here $u$ is upper semicontinuous, may take $-\infty$, and on each affine complex line it satisfies subharmonic comparison with functions harmonic on a disc and continuous up to its boundary.
- [Plurisubharmonicity on an open set by restriction to complex lines](../../complex-analysis/several-complex-variables/complex-hessian/line-tests-for-plurisubharmonicity/plurisubharmonic-on-an-open-set.md)

## Proof depends on

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): write $M=u(p)$. If $M=-\infty$ there is nothing to prove. Otherwise take a holomorphic disc in $X$ passing through a point of value $M$. Its pullback $v$ of $u$ is subharmonic and bounded above by $M$. Center a closed parameter disc at a point where $v=M$. If $v<M$ somewhere on its bounding circle, upper semicontinuity gives an open arc where $v<M-\delta$ for some $\delta>0$. Lower the constant boundary data $M$ by a continuous, nonzero bump supported on that arc with values in $[0,\delta]$. Its harmonic extension still majorizes $v$ by comparison.
- [Mean-value property of harmonic functions, and its converse](harmonic-on-nhd-iff-forall-average-close.md): at the center the harmonic extension equals the average of the lowered boundary data, by taking circle means from within and passing to the boundary by continuity. That average is strictly below $M$, a contradiction. Every sufficiently small circle about a maximizing parameter therefore consists of maximizing parameters.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): the set of maximizing parameters is open by the circle argument and closed by upper semicontinuity. It is nonempty, so it is the whole parameter disc. To reach $q\in X$, use a finite chain of analytic discs in $X$ joining $p$ to $q$. Constancy on each disc transmits the value $M$ at the common point to the next disc, hence to $q$.

## Expansion

Attach the forward implication that points of an irreducible analytic subvariety can be joined by a finite chain of analytic discs (Exercise 6.7.9, p. 196) and the subharmonic pullback to such a disc (Corollary 2.4.11, p. 88).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=196), v4.5 (December 9, 2026), §6.7. The maximum principle on $X$ is posed as an exercise in Exercise 6.7.10, printed p. 196. Only the forward direction of Exercise 6.7.9 on the same page is used. For global irreducibility see Definition 6.7.1, p. 193; for holomorphic pullback see Corollary 2.4.11, p. 88. Proposition 2.4.4, p. 81, gives the one-variable maximum principle, including the upper-semicontinuous case.
