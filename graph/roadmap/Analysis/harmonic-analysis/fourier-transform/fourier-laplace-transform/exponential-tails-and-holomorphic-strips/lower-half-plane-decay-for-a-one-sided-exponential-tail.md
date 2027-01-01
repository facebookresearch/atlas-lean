# Lower half-plane decay for a one-sided exponential tail

Let $u:\mathbb R\to\mathbb C$ be Lebesgue measurable, and fix real rates $a<b$ and a constant $C>0$ such that $|u(x)|\le Ce^{-ax}$ for $x\le0$ and $|u(x)|\le Ce^{-bx}$ for $x\ge0$. Use the transform $F(z)=(2\pi)^{-1}\int_{\mathbb R}u(x)e^{-ixz}\,dx$. If also $u(x)=0$ for $x\le0$, the same integral converges absolutely and is holomorphic on $\operatorname{Im}z<a$. For every $\varepsilon>0$, $F(z)\to0$ as $|z|\to\infty$ subject to $\operatorname{Im}z\le a-\varepsilon$. This includes escape to large negative imaginary part, not only escape in the real direction.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=202), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, introduction (b), (5.2.B.3) with (5.2.B.1)–(5.2.B.2), pp. 191–192. This is the stated sufficient half-plane, not a maximal domain of extension. Ivrii states the half-plane convergence, holomorphy and decay. The bound used above far down the half-plane is an independent estimate, not a quantitative rate attributed to the text.
