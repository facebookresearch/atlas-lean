# One-sided frequency sums at a jump

Let $f$ be a complex-valued $2\pi$-periodic function, continuously differentiable on each of finitely many open pieces of a period, with finite one-sided limits of $f$ and $f'$ at their ends. Set $c_n=(2\pi)^{-1}\int_0^{2\pi} f(t)e^{-int}\,dt$. Consider separately the positive and negative frequency sums at $x$,

$$\sum_{n=1}^{N} c_n e^{inx},\qquad \sum_{n=1}^{N} c_{-n}e^{-inx}.$$

At a point of continuity both sums have limits, and their sum together with $c_0$ gives $f(x)$. At a genuine jump, where $f(x+)\ne f(x-)$, neither one-sided sum converges. Nevertheless, adding the two sums at the **same** cutoff $N$ and including $c_0$ gives a limit equal to $(f(x+)+f(x-))/2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=173), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, Remark 4.5.1(c), p. 163, (4.5.23), with coefficient convention (4.5.19), p. 162, and the piecewise regularity in Definition 4.4.1, p. 152. The remark defines bilateral convergence by convergence of both one-sided sums, says it fails at jumps, and gives the matched-cutoff limit (4.5.23). Together these assertions rule out convergence of either one-sided sum at a genuine jump.
