# Holomorphy and decay between two exponential tail rates

Let $u:\mathbb R\to\mathbb C$ be measurable. Assume there exist $a<b$ and $C>0$ with $|u(x)|\le Ce^{-ax}$ for $x\le0$ and $|u(x)|\le Ce^{-bx}$ for $x\ge0$. Use the transform $F(z)=(2\pi)^{-1}\int_{\mathbb R}u(x)e^{-ixz}\,dx$. The integral converges absolutely and $F$ is holomorphic on $a<\operatorname{Im}z<b$. For every $\varepsilon>0$ with $a+\varepsilon\le b-\varepsilon$, $F(z)\to0$ as $|z|\to\infty$ within $a+\varepsilon\le\operatorname{Im}z\le b-\varepsilon$. The two strict tail inequalities for the height are independent; no convergence on either edge of the open strip is asserted.

## Depends on

- [Fourier–Laplace transform](../fourier-laplace.md): the linked convention has $e^{-2\pi i xw}$ and no prefactor. Wherever the integral converges, take $w=z/(2\pi)$ and divide its value by $2\pi$.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): at height $\eta=\operatorname{Im}z$, the integrand is bounded in modulus by $Ce^{(\eta-a)x}$ on the left and $Ce^{-(b-\eta)x}$ on the right. Every closed interior substrip has a common integrable exponential envelope.
- [The Fourier–Laplace transform of an integrable compactly supported function is entire](../differentiable-fourier-laplace.md): truncate the input to a finite interval, where it is integrable. These truncated transforms are entire, without any claim of compact support for the original input.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the integrals of the common tail envelope tend to zero as the truncation radius increases, giving locally uniform convergence of the entire transforms.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the family $x\mapsto u(x)e^{\eta x}$ is continuous in $L^1$ as the height varies in a compact interior interval, by the common envelope.
- [The image of a compact subset under a map continuous on it](../../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the image of that height interval is compact in the norm on integrable functions. Cover it by a finite net, apply Fourier decay to each net element, and use the integral-norm bound for the error. This proves uniformity in height.

## Expansion

Attach real-line Riemann–Lebesgue decay for an integrable complex density, used for the closed-substrip conclusion on p. 191. The circle Fourier-coefficient statement does not cover arbitrary real frequencies.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=201), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, introduction (a), (5.2.B.1)–(5.2.B.2) and the statement immediately following, p. 191. The text states absolute convergence through the tail bound, holomorphy and substrip decay; the proof inputs below give a verification.
