# Kingman limit of the neutral serial-transfer Cannings model

**Neutral serial-transfer model.** Fix $r > 0$ and $\gamma > 1$. Each day starts with $N$ founders, whose families grow by binary splitting at rate $r$ (Yule processes) until the deterministic time $\sigma = \log\gamma / r$ ([stopping time](serial-transfer-stop.md)). A founder's family size is then $k \ge 1$ with [probability](yule-family-mass.md) $y(k) = p(1-p)^{k-1}$, where $p = e^{-r\sigma} = 1/\gamma$: a geometric law with mean $\gamma$. The founders of the next day are a uniform sample of $N$ individuals of the end-of-day population. The days form a [Cannings model](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md) $W_N$ with days as generations, whose one-day law is fixed as follows: the [mass of each offspring-count vector](offspring-law-mass.md) $\nu = (\nu_1, \dots, \nu_N)$ is

$$\sum_{K \in \mathbb{N}^N} \Big(\prod_{i=1}^N y(K_i)\Big)\, h(K, \nu),$$

where $h(K, \nu)$ is the [multivariate hypergeometric mass](sample-count-mass.md) of the offspring counts $\nu$ when $N$ founders are sampled without replacement from families of sizes $K_1, \dots, K_N$.

**Theorem.** Sample $n$ individuals at day $0$ and let $B^{(N,n)}_g$ be the partition of $\{1,\dots,n\}$ whose blocks group the individuals sharing an ancestor $g$ days earlier (the source samples $n \le N$ individuals; when $n > N$ the ancestral chain takes identity steps). Let $s = 2(1 - 1/\gamma)$ ([time scale](serial-transfer-scale.md)). Then for every $n$ and every $T > 0$, as $N \to \infty$:

1. the [rescaled ancestral partition process](rescaled-ancestral-path.md) $\bigl(B^{(N,n)}_{\lfloor N t / s \rfloor}\bigr)_{t \in [0, T]}$ converges in distribution, in the [Skorokhod $J_1$ space](skorokhod-partition-space.md) of càdlàg partition-valued paths on $[0, T]$, to [Kingman's $n$-coalescent](kingman-path.md) started from singletons;
2. for times $0 \le t_0 \le \dots \le t_k$, the [finite-dimensional distributions](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/chain-fdd.md) of $\bigl(B^{(N,n)}_{\lfloor N t_i / s \rfloor}\bigr)_{i \le k}$ converge to those of [Kingman's $n$-coalescent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/kingman-fdd.md);
3. the [pair-coalescence probability](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md) per day $c_{\gamma,N}$ satisfies $N c_{\gamma,N} \to s$;
4. the [coalescent effective population size](coal-effective-size.md) $N_e = 1/c_{\gamma,N}$ satisfies $N_e\, s / N \to 1$: $N_e \sim N/(2(1-1/\gamma))$ days.

## Sources

- Adrián González Casanova, Noemi Kurt, Anton Wakolbinger, Linglong Yuan, "An individual-based model for the Lenski experiment, and the deceleration of the relative fitness", *Stochastic Processes and their Applications* 126 (2016), 2211–2252, <https://doi.org/10.1016/j.spa.2016.01.009>; preprint arXiv:1505.01751, <https://doi.org/10.48550/arXiv.1505.01751>. Numbering of the arXiv version: neutral model Definition 2.1, sampling rule Definition 2.3, ancestral process Definition 2.4, Theorem 2.5, proof in Appendix A.
