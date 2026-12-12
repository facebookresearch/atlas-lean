# Learnability equals polylogarithmic compressibility in multiclass and approximate compressibility in general learning

In multiclass classification, learnability is equivalent to sample compression of size polylogarithmic in the sample size; under general bounded losses it is equivalent to approximate compression of size independent of the sample size.

Let $Z$ be the example space, $\mathcal{F}$ an ambient class of hypotheses containing the comparator class $H$ and every reconstruction below, and $\ell : \mathcal{F} \times Z \to [0,1]$ a loss, with empirical loss $L_S$ and population loss $L_D$ (measurable as needed); for multiclass classification $\mathcal{F}$ is the set of all functions $X \to Y$ and $\ell$ the $0$-$1$ loss. A selection scheme $(\kappa, \rho)$ of size $k(m)$ maps each sample $S$ of size $m$ to a sub-sample of $S$ plus side information, with $k(m)$ bounding the number of retained examples plus side-information bits, and reconstructs a hypothesis $\rho(\kappa(S)) \in \mathcal{F}$ (not necessarily in $H$). It is a sample compression scheme if $L_S(\rho(\kappa(S))) = 0$ for every realizable $S$ (multiclass $0$-$1$ loss), and an $\varepsilon$-approximate agnostic sample compression scheme if $L_S(\rho(\kappa(S))) \le \inf_{h \in H}L_S(h) + \varepsilon$ for every $S$.

**Theorem (David-Moran-Yehudayoff; Theorems 3.1, 3.3, 4.2 and 4.3).** (i) For multiclass classification with arbitrary label set (polylogarithmic compression), if $H$ is PAC learnable with rate $d(\varepsilon,\delta)$, it has a sample compression scheme of size $O\big(d_0\log m\log\log m + d_0\log m\log d_0\big)$ with $d_0 = d(1/3, 1/3)$, and every class with the uniform convergence property has a compression scheme of size independent of $m$; conversely a scheme of size $k(m) \le m/2$ with $k(m)\log m/m \to 0$ yields PAC learning. Agnostic and realizable multiclass learnability are equivalent. (ii) For bounded losses, if $H$ is agnostically learnable with rate $d(\varepsilon,\delta)$, then for every $\varepsilon > 0$ it has an $\varepsilon$-approximate agnostic compression scheme of size $O(d\log d)$ with $d = \min_{\delta < 1}d(\varepsilon,\delta)$, independent of $m$. Conversely, for an $\varepsilon$-approximate agnostic scheme of size $k$ and $m$ with $k(m) \le m/2$, for every $D$ and $\delta$,

$$
\Pr_{S \sim D^m}\Big( L_D(\rho(\kappa(S))) > \inf_{h \in H}L_D(h) + \varepsilon + 100\sqrt{\frac{k\log(m/k) + \log(1/\delta)}{m}} \Big) < \delta ,
$$

with the convention $k\log(m/k) = 0$ when $k = 0$.

Hence $H$ is agnostically learnable if and only if for every $\varepsilon > 0$ it has an $\varepsilon$-approximate agnostic compression scheme of size bounded independently of $m$.

## Expansion

Compression implies learning by the generalization bound for compression schemes: a fixed small subsample and side information determine the output, and a union bound over subsamples controls its risk. Learning implies compression by boosting: run a constant-accuracy learner on subsamples of fixed size, use the minimax theorem to obtain a distribution over the resulting hypotheses that is correct at every sample point with probability above one half, and sparsify it to a majority vote of $O(\log m)$ hypotheses, each encoded by its subsample; the logarithmic size is unavoidable in general because some learnable multiclass classes admit no bounded-size scheme. A good expansion adds pages for approximate compression and the boosting-to-compression argument.

## Depends on

- [Labelled sample compression scheme](../labelled-sample-compression-scheme.md)
- [Learners and agnostic PAC learnability](../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Littlestone-Warmuth compression bound in the realizable setting](../realizable-compression-bound.md)
- [Moran-Yehudayoff weak learning on subsamples via the minimax theorem](../weak-learning-on-subsamples.md)
- [Agnostic sample compression generalization bounds](../agnostic-compression-bounds.md)

## Sources

- Ofir David, Shay Moran, Amir Yehudayoff, *Supervised learning through the lens of compression*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016) (2016), Theorems 1.1-1.3 and Sections 3-5 (multiclass and general-loss compressibility). [https://proceedings.neurips.cc/paper_files/paper/2016/hash/59f51fd6937412b7e56ded1ea2470c25-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2016/hash/59f51fd6937412b7e56ded1ea2470c25-Abstract.html)
