# The calendar-time law of a neutral Wright–Fisher solution

Let $x\in[0,1]$ and let $\nu:[0,\infty)\to(0,\infty)$ be continuous. Write

$$
\Lambda(t)=\int_0^t\frac{ds}{\nu(s)},\qquad H=\lim_{t\to\infty}\Lambda(t),\qquad
L_0 f(z)=\tfrac12 z(1-z)f''(z).
$$

Let $X$ be any progressively measurable $[0,1]$-valued process on a filtered probability
space with $X_0=x$ almost surely. Suppose $X$ solves the
[time-inhomogeneous martingale problem](../time-inhomogeneous-martingale-problem.md)
for $A_t=\nu(t)^{-1}L_0$ with every $f\in C^2(\mathbb R)$ as a test function. Let $Y$
be the [continuous neutral Wright–Fisher diffusion](../../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/modified-process.md)
started at $x$. Write $\mathcal L$ for law.

The finite-dimensional laws agree in both regimes, $H<\infty$ and $H=\infty$: for each
positive integer $n$ and all $t_1,\ldots,t_n\ge 0$,

$$
\mathcal L(X_{t_1},\ldots,X_{t_n})
=\mathcal L(Y_{\Lambda(t_1)},\ldots,Y_{\Lambda(t_n)}).
$$

If $X$ has continuous paths, then in both cases

$$
\mathcal L(X)=\mathcal L(Y\circ\Lambda)
\quad\text{on } C([0,\infty),[0,1])
$$

with the Borel $\sigma$-algebra of the compact-open topology. For $\nu\equiv 1$ this
is uniqueness in law for the neutral diffusion started at $x$. The
[fixation and absorption probabilities](fixation-from-the-path-law.md) concern this
continuous-path law.

## Depends on

- [Time-inhomogeneous martingale problem](../time-inhomogeneous-martingale-problem.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingale problem for the Wright–Fisher diffusion](../is-wright-fisher-solution.md)
- [Backward generator of the Wright–Fisher diffusion with selection](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Continuous modified Wright–Fisher process](../../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/modified-process.md)
- [Equality in distribution on different measure spaces](../../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [The compact-open topology](../../../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md)

## Proof depends on

- [Deterministic clock change for martingale problems](../deterministic-clock-change-for-martingale-proble.md)
- [Neutral uniqueness before a finite clock horizon](finite-clock-horizon.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [The neutral Wright–Fisher realization solves the martingale problem](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/is-wright-fisher-solution-zero-modified.md)
- [Evaluation of a continuous map at a fixed point is measurable](measurable-evaluation.md)
- [Testing measurability into a continuous function space by evaluation](measurable-by-evaluation.md)
- [Continuous precomposition on path spaces](continuous-precomposition.md)
- [Measurable maps preserve equality in distribution](measurable-images.md)
- [Moment duality with Kingman's coalescent](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-pow.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Moment determinacy on compact subsets of Euclidean space](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/moment-determinacy-on-compact-subsets-of-r-d-sim.md)

## Expansion

The finite-dimensional statement uses mixed moments at finitely many deterministic
times, with no path regularity assumption beyond progressive measurability. The
continuous-path statement involves the law on the inverse clock's domain $[0,H)$
and the map $w\mapsto w\circ\Lambda$ from $C([0,H),[0,1])$ to $C([0,\infty),[0,1])$.

## Sources

The calendar-time characterization in both path classes is derived here. The references
below specify the conventions for laws, clocks, tests and the neutral process.

- L. Döring, L. Gonon, D. J. Prömel and O. Reichmann, *Existence and uniqueness results for time-inhomogeneous time-change equations and Fokker–Planck equations*, J. Theor. Probab. 34 (2021), 173–205, [arXiv:1812.08579v2](https://arxiv.org/abs/1812.08579v2), §2, p. 3, (2.2)–(2.3) and Remark 2.1 (notions of uniqueness); Assumption 2.6, p. 4, and Proposition 4.5, pp. 13–16 (time change with a cutoff and additional regularity, not the general continuous size history here).
- C. Cuchiero, M. Larsson and S. Svaluto-Ferro, *Polynomial jump-diffusions on the unit simplex*, Ann. Appl. Probab. 28 (2018), 2451–2500, [arXiv:1612.04266v2](https://arxiv.org/abs/1612.04266v2), §2, (2.1)–(2.2), pp. 5–7 (conditional moments for the càdlàg polynomial problem only).
- ATLAS, [neutral generator](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/WrightFisher.lean#L94-L98) at selection coefficient zero, [action on monomials](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/WrightFisher.lean#L436-L440) and [neutral realization](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/library/Domains/Biology/PopulationGenetics/Diffusion/NeutralMartingaleProblem/Markov.lean#L276-L289) (homogeneous problem only).
