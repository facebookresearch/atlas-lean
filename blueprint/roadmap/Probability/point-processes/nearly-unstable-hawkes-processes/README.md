# Nearly unstable Hawkes processes

A Hawkes process is a counting process $N$ with $N_0 = 0$ whose intensity is a baseline rate $\mu > 0$ plus a sum of kernel
contributions from its past jumps, $\lambda_t = \mu + \int_0^t\varphi(t - s)\,dN_s$, for a measurable kernel $\varphi \ge 0$ with $\|\varphi\|_1 < \infty$. When the kernel's mass $\|\varphi\|_1$ tends to $1$ the process is called nearly
unstable. This card defines Hawkes processes and the heavy-tailed nearly unstable sequences, with kernel tails of order
$x^{-1-\alpha}$, $\alpha \in (0, 1)$, together with their rescaled counting and intensity processes.

## Idea

Each jump raises the intensity through the kernel, so the process excites itself, and $\|\varphi\|_1$ measures the strength of this
feedback. Letting $\|\varphi_T\|_1 = a_T \uparrow 1$ at a rate tied to the tail of the kernel, and rescaling time by $T$, gives the
sequences on this card; Jaisson and Rosenbaum study the limits of the rescaled processes (see Sources).

## Statements

- [Nearly unstable heavy-tailed Hawkes sequence](nearly-unstable-heavy-tailed-hawkes-sequence.md)
- [Hawkes process](hawkes-process.md)

## Sources

- T. Jaisson and M. Rosenbaum, "Rough fractional diffusions as scaling limits of nearly unstable heavy tailed Hawkes processes", *The Annals of Applied Probability* 26(5):2860–2882, 2016, <https://doi.org/10.1214/15-aap1164>, Sections 2 and 3.2.
