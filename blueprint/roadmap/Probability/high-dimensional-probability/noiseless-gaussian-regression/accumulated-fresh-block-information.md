# Accumulating fresh conditional information across finite-state blocks

Let $P_i$ be the law of a uniform signal $S\in S^{d-1}$ and a finite state $U_i$ after block $i$, for $0\le i\le b$. In block $i\ge1$ a Markov kernel updates $U_{i-1}$ from that state and $m_i$ independent fresh Gaussian rows $X$ with their exact labels $XS$, where $1\le m_i\le\lfloor d/8\rfloor$. The state spaces have measurable singletons. Suppose each outgoing state takes at most $2^M$ values, so its entropy is at most $B=M\log2$ nats.

Write $\overline I(P)$ for the average of $I(S;U\mid G,GS)$ over integer probe widths $\lceil d/4\rceil\le k\le\lfloor d/2\rfloor$, using the real values in nats. At each width, $G$ consists of $k$ i.i.d. standard Gaussian rows and is jointly independent of the signal–state pair. If $J=\lfloor d/2\rfloor-\lceil d/4\rceil+1$, then for an absolute $C>0$ and all sufficiently large $d$,

$$
\overline I(P_b)-\overline I(P_0)
\le \sum_{i=1}^b\left[Cm_i+\frac{m_i}{J}\left(C+\frac{B}{\lfloor d/8\rfloor}\right)+\frac{B}{\lfloor d/32\rfloor}\right].
$$

Thus for each fixed $A>0$, $M\le Ad^2$ bounds the increase by $C_A bd$. For $M(d)=o(d^2)$ one may use the single constant for $A=1$ in all sufficiently large dimensions; only the threshold depends on the sequence. This is an increase from $P_0$, not an assertion that an arbitrary incoming state starts with zero information. Nor is this conditional information the ordinary mutual information of the final estimate.

## Depends on

- [Conditional information from marginal kernels](conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

- [Averaged fresh information across a finite-memory Gaussian block](hybrid-averaged-block-information.md)
- [Entropy is at most the logarithm of the alphabet size](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)

## Proof sketch

Sum the one-block inequality along the successive laws. Each intermediate real-valued information cancels. The empty sum for $b=0$ is zero; for positive $b$, the three denominators are all of order $d$.

## Sources

- [Product law of independent standard Gaussian rows](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Basic.lean#L20-L21).
- [One-block inequality and its proof, `hybridBlockMain`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Hybrid.lean#L97-L118); [probe widths, averaging, entropy convention and kernel hypotheses](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/HybridModel.lean#L54-L85).
- [Comparator specification for the one-block theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.json).
- [Finite telescoping, `Finset.sum_range_sub`, as applied to information increments](https://github.com/facebookresearch/atlas-lean/blob/618041f21d0137d0fcc8b16141a8d57d2d5ccfb1/MathlibExt/InformationTheory/Shearer.lean#L840-L851).
