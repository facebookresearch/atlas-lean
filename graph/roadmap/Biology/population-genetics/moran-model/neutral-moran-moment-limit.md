# Fixed-time Moran moments in the Wright–Fisher limit

Fix an integer $n\ge 1$ and a real time $t\ge 0$. For each integer $N\ge n$,
start the neutral Moran count $X^{(N)}$ at an integer $x_N\in\{0,\ldots,N\}$.
Use rate $1/2$ per ordered replacement and suppose $x_N/N\to p\in[0,1]$.

Let $G_n$ be Kingman's block-counting generator on $\{0,\ldots,n\}$, with
rate $\binom k2$ from $k$ to $k-1$ for $k\ge 2$. Let $K_t$ be the neutral
Wright–Fisher transition kernel with absorbing endpoints and generator
$(Lf)(y)=\tfrac12 y(1-y)f''(y)$ for $f\in C^2([0,1])$ and $y\in[0,1]$. Then

$$\lim_{N\to\infty}\mathbb E_{x_N}\!\left[\left(\frac{X^{(N)}_t}{N}\right)^n\right]
=\sum_{k=1}^{n}(e^{tG_n})_{nk}\,p^k
=\int_{[0,1]} y^n\,K_t(p,dy).$$

The sum starts at $1$ because the ancestral count starts at $n$ and never
reaches $0$. Both $n$ and $t$ stay fixed in this moment limit.

## Depends on

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [Mutant count generator on the Moran pair clock](neutral-moran-count-generator.md)
- [Moran rate matrix](../selection-migration-and-transmission/fitness-landscapes/moran-rate-matrix.md)
- [Ancestral counts on the Moran pair clock](neutral-moran-ancestry.md)
- [Kingman's block-counting generator](../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)
- [Finite-chain transition semigroup](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Wright–Fisher generator with selection coefficient zero](../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Neutral Wright–Fisher transition kernel](../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)

## Proof depends on

- [The all-mutant sampling matrix](moran-sampling-matrix.md)
- [Finite neutral Moran sampling duality](neutral-moran-sampling-duality.md)
- [Error from sampling mutants with replacement](moran-sampling-error.md)
- [The block count never increases](../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/exp-smul-block-counting-generator-of-lt.md)
- [Truncation consistency of the block-counting semigroup](../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/exp-smul-block-counting-generator-cast-l.md)
- [Kernel form of Wright–Fisher moment duality](../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/integral-wf-transition-kernel-x-pow.md)

## Sources

- R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, Proposition 3.1, Theorem 4.1, Remark 4.2 and (4.8)–(4.12). Here $u=e=\beta=0$, $\gamma=N/2$, $c=1/2$, $k_N=N-x_N$ and $y=1-p$: the mutants are the type counted by the complementary frequency in (4.12).
