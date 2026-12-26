# Absorption at frequency zero under constant genic selection

Let $\sigma \in \mathbb R$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge 0},\mu)$ be a filtered probability space. Suppose $X$ solves the [Wright–Fisher martingale problem](../../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with constant selection coefficient $\sigma$ and no mutation. Each $X_t$ is strongly measurable with respect to $\mathcal F_t$, every path is continuous with values in $[0,1]$, and for every twice continuously differentiable $f:\mathbb R\to\mathbb R$ the process

$$f(X_t)-f(X_0)-\int_0^t (L_\sigma f)(X_r)\,dr$$

is a martingale, where the [generator](../../wright-fisher-diffusion/generator.md) is

$$(L_\sigma f)(x)=\tfrac12 x(1-x)f''(x)+\sigma x(1-x)f'(x).$$

Then for $\mu$-almost every $\omega$, simultaneously for all real times $0\le s\le t$,

$$X_s(\omega)=0 \quad\Longrightarrow\quad X_t(\omega)=0.$$

## Sources

- ATLAS, [`IsWrightFisherSolution.ae_stay_zero`](https://github.com/facebookresearch/atlas-lean/blob/70317c4773f5551a01c33c9570525ae0993d0692/library/Domains/Biology/PopulationGenetics/Diffusion/KimuraFixationProcess.lean#L776-L782).
