# Diffusion limit of low-mutation $F_{ST}$ in the finite island model

Fix $d\ge 2$ equal demes and $M>0$. Use the [neutral island diffusion](neutral-island-frequency-diffusion.md)
with $c=1$ and $b=M/2$: each lineage in its [pair moment equation](island-frequency-moment-equations.md)
moves to each other deme at rate $M/[2(d-1)]$, and a pair in one deme coalesces at rate one.

For $N$ diploids per deme take the slow-migration scaling $m=M/(4N)$, where $m$ is the fraction
coming from **all** other demes together. For $N$ large enough that $m<1$, sample two distinct gene
copies by the [within-deme or total-population rule](island-low-mutation-limit.md). Conditional on
the genealogy, mutations occur independently across all transmissions on both branches, with
probability $0<v<1$ per transmission. Write $F_{0,N}(v)$ and $\bar F_N(v)$ for the respective
probabilities of no mutation on either branch since the common ancestor. Take the low-mutation limit
first. The equilibrium fixation index in the diffusion scaling is

$$
\lim_{N\to\infty}\left(\lim_{v\downarrow0}
\frac{F_{0,N}(v)-\bar F_N(v)}{1-\bar F_N(v)}\right)
=\frac{\bar T-T_0}{\bar T}
=\frac{1}{1+M\left(\frac{d}{d-1}\right)^2}.
$$

The middle expression is [Slatkin's index](../../coalescent-theory/structured-coalescent/slatkin-fst.md):
$T_0$ is the [within-deme mean](../../coalescent-theory/structured-coalescent/within-time.md) and
$\bar T$ the [total mean](../../coalescent-theory/structured-coalescent/total-time.md) for the ancestral pair,
in units of $2N$ generations. The total sample can come from a single deme.

With $M$ fixed, the finite-deme correction is of order $1/d$. In the
[many-deme limit](../../coalescent-theory/structured-coalescent/tendsto-slatkin-fst.md) the index tends to
$1/(1+M)$, the same value as in [Wright's limit](tendsto-island-equilibrium.md) of the
[equilibrium](island-equilibrium.md) of the [infinite-pool identity recursion](island-step.md).

## Depends on

- [Identity-by-descent recursion in Wright's island model](island-step.md)
- [Equilibrium of the infinite-pool recursion](island-equilibrium.md)
- [Neutral allele-frequency diffusion on symmetric islands](neutral-island-frequency-diffusion.md)
- [Frequency moments and the ancestral pair on symmetric islands](island-frequency-moment-equations.md)
- [Low-mutation identity ratio in the finite island model](island-low-mutation-limit.md)
- [Transition rates of the two-lineage structured coalescent](../../coalescent-theory/structured-coalescent/rate.md)
- [Mean coalescence time within a deme](../../coalescent-theory/structured-coalescent/within-time.md)
- [Slatkin's mean total coalescence time](../../coalescent-theory/structured-coalescent/total-time.md)
- [Slatkin's $F_{ST}$](../../coalescent-theory/structured-coalescent/slatkin-fst.md)

## Proof depends on

- [Frequency moments and the ancestral pair on symmetric islands](island-frequency-moment-equations.md)
- [Low-mutation identity ratio in the finite island model](island-low-mutation-limit.md)
- [Identity before mutation for a pair of island lineages](island-identity-with-mutation.md)
- [Mean coalescence times in the finite island model](../../coalescent-theory/structured-coalescent/first-step-equations-iff.md)
- [Slatkin's $F_{ST}$ for the finite island model in closed form](../../coalescent-theory/structured-coalescent/slatkin-fst-eq.md)
- [Slatkin's $F_{ST}$ for many demes](../../coalescent-theory/structured-coalescent/tendsto-slatkin-fst.md)
- [Wright's $F_{ST} = 1/(1 + 4Nm)$](tendsto-island-equilibrium.md)

## Sources

- R. A. Blythe and A. J. McKane, *Stochastic Models of Evolution in Genetics, Ecology and Linguistics*,
  J. Stat. Mech.: Theory Exp. (2007), [arXiv:cond-mat/0703478v1](https://arxiv.org/abs/cond-mat/0703478v1),
  §4.1, p. 31 (neutral mutations on a given genealogy); §5, p. 35 (symmetric islands); §5.1,
  pp. 36–38, (106), (110)–(112) and the mutation model at (113); pp. 39–40, (114)–(115), the
  slow-migration paragraph, the first equality of (116) and the text immediately following it.
  Here $d$ counts islands and $2N$ counts gene copies per island.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  [author's final TeX version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), §4.5, p. 148;
  §4.6, p. 150 ($M=4Nm$), Theorems 4.12–4.13 and the weights just before (4.15); §4.7, pp. 157–158,
  (4.21)–(4.24), including the no-mutation formula after (4.21) and the squared correction in (4.23).
  The low-mutation limit follows Blythe and McKane (114); Durrett's (4.22) is an approximation at
  positive mutation.
- R. A. Blythe, *Ordering in voter models on networks: Exact reduction to a single-coordinate diffusion*,
  J. Phys. A: Math. Theor. 43 (2010), 385003, [arXiv:1006.1557v2](https://arxiv.org/abs/1006.1557v2),
  §§4–5, (18)–(19), (29)–(31), and §7.1, first paragraph (ancestral rates in the frequency moments).
