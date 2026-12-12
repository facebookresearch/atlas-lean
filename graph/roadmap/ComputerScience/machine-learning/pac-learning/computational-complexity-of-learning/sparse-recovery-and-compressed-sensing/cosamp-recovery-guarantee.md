# CoSaMP recovers sparse signals with RIP-based guarantees

Under a restricted isometry condition of order $2s$, the greedy CoSaMP algorithm returns a $2s$-sparse approximation whose error is within a constant of the scaled $\ell_1$ tail plus noise, after $O(1 + \log^{+}(\|x\|_2/\eta))$ iterations, each costing a few matrix-vector products.

Let $s \ge 2$ be an integer, $\Phi \in \mathbb{C}^{m \times N}$ with restricted isometry constant $\delta_{2s} \le c$ for a sufficiently small absolute constant $c$, $u = \Phi x + e$ for arbitrary $x \in \mathbb{C}^N$ and noise $e$, $x_r$ a best $r$-term approximation of $x$, and $\eta > 0$ a precision parameter. CoSaMP iterates: form the proxy $\Phi^*v$ of the current residual $v$, merge the $2s$ largest proxy coordinates with the current support, solve least squares on the merged support (exactly, or approximately by a fixed number of iterations of a Krylov or Richardson solver as in the source's cost model), prune to the $s$ largest entries, and update the residual. The guarantee below concerns the iterate after $O(1 + \log^{+}(\|x\|_2/\eta))$ iterations, with $\log^{+}(u) = \max(\log u, 0)$ for $u > 0$ and $\log^{+}(0) = 0$; observable halting criteria are discussed separately in the source.

**Theorem (Needell-Tropp).** CoSaMP produces a $2s$-sparse approximation $a$ with

$$
\|x - a\|_2 \le C\max\Big\{ \eta,\ \frac{1}{\sqrt s}\big\|x - x_{\lfloor s/2\rfloor}\big\|_1 + \|e\|_2 \Big\}
$$

for an absolute constant $C$. With the inexact least-squares cost model its running time is $O\big(\mathcal{L}\,(1 + \log^{+}(\|x\|_2/\eta))\big)$, where $\mathcal{L}$ bounds the cost of a matrix-vector multiply with $\Phi$ or $\Phi^*$, and its working storage is $O(N)$; for $x = 0$ the bound holds after $O(1)$ iterations.

## Expansion

Each iteration reduces the error of the current approximation by a constant factor up to the unrecoverable energy $\|x - x_{\lfloor s/2\rfloor}\|_1/\sqrt s + \|e\|_2$: the restricted isometry property makes the proxy identify most of the large coordinates of the residual, least squares on the merged support is well conditioned, and pruning loses at most a constant factor. After $O(1 + \log^{+}(\|x\|_2/\eta))$ iterations (a constant number when $\eta \ge \|x\|_2$, in particular when $x = 0$), each dominated by a few matrix-vector products and an inexact least-squares solve, the stated bound follows. A good expansion adds pages for the identification, estimation and pruning lemmas.

## Depends on

- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Proof depends on

- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Sources

- Deanna Needell, Joel A. Tropp, *CoSaMP: iterative signal recovery from incomplete and inaccurate samples*, Applied and Computational Harmonic Analysis 26(3) (2009), Theorem A. <https://doi.org/10.1016/j.acha.2008.07.002>
- Deanna Needell, Joel A. Tropp, *CoSaMP: iterative signal recovery from incomplete and inaccurate samples*, arXiv:0803.2392v2 (2008), Theorem A (wording of the 2s-sparse output and running time) and Section 2.5 (iterates). [https://arxiv.org/abs/0803.2392v2](https://arxiv.org/abs/0803.2392v2)
