# Entrance law of the Wright–Fisher diffusion from frequency zero

Let $\sigma$ be real and let $(\kappa_t)_{t \ge 0}$ be the [transition kernels of the Wright–Fisher diffusion with genic selection](../../construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/selection-feller-semigroup-and-transition-kernel.md) $\sigma$, without mutation, on $[0, 1]$: the diffusion with generator $\frac12 y(1 - y)f''(y) + \sigma y(1 - y)f'(y)$, absorbed at $0$ and at $1$; the unit of time is $2N$ generations. Let $S(y) = \int_0^y e^{-2\sigma z}\,dz$ be its [scale function](../../selection-duality-and-general-one-dimensional-di/scale-function.md), so that $S(0) = 0$ and $S'(0) = 1$, and for $t \ge 0$ and $0 < x \le 1$ define the measure $\kappa^{\uparrow}_t(x, \cdot)$ on $(0, 1]$ by

$$\kappa^{\uparrow}_t(x, dy) = \frac{S(y)}{S(x)}\,\kappa_t(x, dy).$$

Then:

1. $(\kappa^{\uparrow}_t)_{t \ge 0}$ is a semigroup of probability kernels on $(0, 1]$, and it is the transition semigroup of a diffusion whose paths never reach $0$;
2. for every $t > 0$ the laws $\kappa^{\uparrow}_t(x, \cdot)$ converge weakly on $[0, 1]$, as $x \downarrow 0$, to a probability measure $\kappa^{\uparrow}_t(0, \cdot)$ with $\kappa^{\uparrow}_t(0, \{0\}) = 0$, and these laws, with the point mass at $0$ as $\kappa^{\uparrow}_0(0, \cdot)$, extend the semigroup to $[0, 1]$: so $0$ becomes a starting point of the diffusion, and a path that begins there does not come back to it;
3. the measures $\lambda_t(dy) = S(y)^{-1}\kappa^{\uparrow}_t(0, dy)$ on $(0, 1]$, $t > 0$, form an entrance law for $(\kappa_t)$, that is, $\int_{(0, 1]}\kappa_t(x, A)\,\lambda_s(dx) = \lambda_{s + t}(A)$ for all $s > 0$, $t \ge 0$ and Borel $A \subseteq (0, 1]$;
4. for $t > 0$ and continuous $f : [0, 1] \to \mathbb{R}$ vanishing in a neighbourhood of $0$, with $x_N = 1/(2N)$,

    $$\lim_{N \to \infty}2N\int_{(0, 1]}f(y)\,\kappa_t(x_N, dy) = \int_{(0, 1]}f(y)\,\lambda_t(dy).$$

## Remarks

The source's claims beyond the statement above. Evans, Shvets and Slatkin start from a diffusion on $[0, 1]$ with a general drift and infinitesimal variance, its semigroup $(P_u)$ and its scale function $s$ with $s(0) = 0$. Their (8) assigns the kernels $P^{\uparrow}_u(x, dy) = s(x)^{-1}P_u(x, dy)\,s(y)$ to a diffusion for which $0$ is out of reach. Their (9) lets $x \downarrow 0$ in these kernels, which adds $0$ as a starting point that the path leaves for good. When $s'(0) > 0$, normalised to $s'(0) = 1$, their (10) finds $\lambda_u(dy) = P^{\uparrow}_u(0, dy)/s(y)$ as the limit of $2N\rho\,P_u(1/(2N\rho), dy)$ for $N \to \infty$, in a population of $2N\rho$ gene copies, and before (12) they call $(\lambda_u)$ an entrance law for $(P_u)$. All of this is in Section 3. For this theory they cite Pitman and Yor (1982), Section 3 (not read; unverified).

They write these limits as limits of measures and name no mode of convergence. The sharper form above is this page's formulation of their statement: in 1, that the kernels are probability kernels; in 2, weak convergence on $[0, 1]$ to a probability measure that gives $0$ no mass; in 3, the identity that spells out what an entrance law is; in 4, the test functions, continuous on $[0, 1]$ and zero near $0$. Their example before (21) has genic selection and lets the population size change over time; here $\rho = 1$ at all times, and their $P_u$, $P^{\uparrow}_u$ and $\lambda_u$ are $\kappa_t$, $\kappa^{\uparrow}_t$ and $\lambda_t$. For them, informally, $P^{\uparrow}$ is the original diffusion kept off $0$ by conditioning, and $(\lambda_u)$ is an infinite mass that the original diffusion carries away from $0$.

The scale function $S$ is a multiple of [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md), so for $x > 0$ the factor $S(y)/S(x)$ in $\kappa^{\uparrow}_t$ is the chance of fixation from $y$ over the chance of fixation from $x$. Durrett conditions on fixation with exactly this factor: put in front of the transition density from $x$ to $y$, it gives the density for the paths that fix (Section 7.9, p. 287). In the notation of this page, his law of the frequency at time $t$ given fixation is $\kappa^{\uparrow}_t(x, \cdot)$. For the corresponding generator, see the [diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md).

## Depends on

- [Feller semigroup and transition kernels of the Wright–Fisher diffusion with selection](../../construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/selection-feller-semigroup-and-transition-kernel.md)
- [Scale function of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/scale-function.md)

## Proof depends on

- [Kimura's fixation probability, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-fixation.md)
- [Doob h-transform: the Wright–Fisher diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md)

## Expansion

The source gives no proof. A good expansion states two results that a proof of 1–4 needs, each on a page of its own with its source:

- the martingale problem on $C^2[0, 1]$ for the generator of the [diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md) is well posed from every starting point in $[0, 1]$, the point $0$ included, and its transition semigroup has the Feller property;
- its solution started at $0$ is almost surely in $(0, 1]$ at every time $t > 0$.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>: Section 3, (8) and (9), the $h$-transform and its extension to $0$; (10) and the text before (12), the entrance law and the limit from a low initial frequency; the example before (21), genic selection with a population size that changes. Section and equation numbers as in arXiv:q-bio/0604010v2.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 7.9, p. 287, the transition density of the paths that fix. Section and page numbers as in the author's copy of the second edition.
