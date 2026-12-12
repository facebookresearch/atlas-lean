# Explicit RIP Matrices with Nearly Linear Row Count

Does there exist a deterministic polynomial-time construction of real $m\times N$ matrices with the restricted isometry property of order $k$ and a fixed constant $\delta<1$ that uses only $m=k(\log N)^{O(1)}$ rows, for all sparsity levels $k$ up to a fixed power of $N$?

For integers $N\ge2$ and $1\le k\le N/2$ and for $\delta\in(0,1)$, a real $m\times N$ matrix $\Phi$ has the restricted isometry property (RIP) of order $k$ with constant $\delta$ if

$$
(1-\delta)\lVert x\rVert_2^2\le\lVert\Phi x\rVert_2^2\le(1+\delta)\lVert x\rVert_2^2\qquad\text{for every }x\in\mathbb{R}^N\text{ with at most }k\text{ nonzero entries}.
$$

Random Gaussian or Bernoulli matrices with $m=O(\delta^{-2}k\log(eN/k))$ rows have this property with high probability. A construction is explicit if a deterministic algorithm, given $N$ and $k$ in unary, outputs every entry of the matrix exactly, as a rational number with numerator and denominator in binary, in total time polynomial in $N$. Constructions with entries such as $\pm m^{-1/2}$ fit this model after rounding each entry to a multiple of $N^{-2}$: since $m\le N$, the rounding error matrix $E$ satisfies $\lVert Ex\rVert_2\le N^{-1}\lVert x\rVert_2$, which changes $\delta$ by $O(1/N)$.

The question: are there constants $\delta\in(0,1)$, $c\in(0,1)$ and $C\ge1$ and an explicit construction that, for all $N\ge2$ and all $1\le k\le\min(N^{c},N/2)$, outputs an $m\times N$ matrix with RIP of order $k$ and constant $\delta$ and

$$
m\le C\,k\,(\log 2N)^{C}?
$$

A separate intermediate target is, for every fixed $\gamma>0$, an explicit construction with $m\le C_\gamma k^{1+\gamma}$ in the same range; neither target implies the other uniformly in $(k,N)$.

## What would settle it

An explicit family meeting the displayed bound for some fixed $\delta$ and $c$ would answer the question positively; reaching $m=k^{1+\gamma}$ for every $\gamma>0$ would already go far past current constructions. A negative answer would require a lower bound for a precise model of explicit constructions; no such unconditional lower bound is known, since certifying RIP is computationally hard in general.

## Status

As of 2026-12-12, Bourgain, Dilworth, Ford, Konyagin and Kutzarova pose the explicit construction of RIP matrices with far fewer rows as an open problem and break the square-root bottleneck in the versions cited; this page does not certify its present status. Constructions certified through mutual coherence need $m=\Omega(k^2)$ rows, because coherence only bounds the restricted isometry constant through $\delta_k\le(k-1)\mu$ ([mutual coherence bounds the restricted isometry constant](../../../machine-learning/transformers-and-language-models/mechanistic-interpretability/coherence-implies-restricted-isometry.md)) and $\mu\gtrsim m^{-1/2}$. Bourgain et al. construct explicit matrices with RIP of order $k$ and $m=O(k^{2-\varepsilon_0})$ rows for a small absolute $\varepsilon_0>0$, in a range $k\approx m^{1/2+\varepsilon_0}$. The survey of Bandeira, Fickus, Mixon and Wong records the problem and the known approaches.

## Depends on

- [Mutual coherence bounds the restricted isometry constant](../../../machine-learning/transformers-and-language-models/mechanistic-interpretability/coherence-implies-restricted-isometry.md)

## Proof depends on

None.

## Sources

- J. Bourgain, S. Dilworth, K. Ford, S. Konyagin and D. Kutzarova, "Explicit constructions of RIP matrices and related problems", Duke Mathematical Journal 159(1) (2011), [https://doi.org/10.1215/00127094-1384809](https://doi.org/10.1215/00127094-1384809); arXiv:1008.4535v3, [https://arxiv.org/abs/1008.4535v3](https://arxiv.org/abs/1008.4535v3).
- A. S. Bandeira, M. Fickus, D. G. Mixon and P. Wong, "The road to deterministic matrices with the restricted isometry property", Journal of Fourier Analysis and Applications 19 (2013).
