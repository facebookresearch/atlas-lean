# Time to the ultimate ancestor of the ancestral selection graph

Let $\sigma \ge 0$, let $n \ge 2$, and let $(N_r)_{r \ge 0}$ be the [ancestral selection graph line count](realized-asg-line-counting-process-countable-ctm.md) started at $N_0 = n$, which jumps from $k$ to $k + 1$ at rate $\sigma k$ and from $k$ to $k - 1$ at rate $\binom k2$: the number of lines of the [ancestral selection graph](ancestral-selection-graph-of-a-sample.md) of a sample of $n$ individuals, at backward time $r$. Let $\tau_n = \inf\{r \ge 0 : N_r = 1\}$, the time at which the graph is reduced to a single line, the ultimate ancestor. Then $\tau_n < \infty$ almost surely, and for $\sigma > 0$

$$\mathbb{E}[\tau_n] = \frac{1}{\sigma} \int_0^1 \frac{1 - v^{n-1}}{1 - v}\,\bigl(e^{2\sigma(1 - v)} - 1\bigr)\, dv < \infty.$$

## Depends on

- [The ancestral selection graph line count as a non-explosive chain](realized-asg-line-counting-process-countable-ctm.md)
- [Ancestral selection graph of a sample](ancestral-selection-graph-of-a-sample.md)

## Proof depends on

- [The ancestral selection graph line count as a non-explosive chain](realized-asg-line-counting-process-countable-ctm.md)

## Proof sketch

For $\sigma = 0$ the chain only jumps down and reaches $1$ after $n - 1$ jumps. For $\sigma > 0$, put $\rho = 2\sigma$: the rates $\sigma k = \rho k/2$ and $\binom k2$ are those of the line count of the ancestral recombination graph with recombination parameter $\rho$, for which Durrett computes $\mathbb{E}[\tau_n] = \frac{2}{\rho}\int_0^1 \frac{1 - v^{n-1}}{1 - v}(e^{\rho(1 - v)} - 1)\, dv$. The jump chain, made absorbing at $1$, steps up from $k$ with probability $\rho/(\rho + k - 1)$; $\varphi(k) = \sum_{j=2}^{k} (j - 2)!/\rho^{j-2}$ makes $\varphi$ of it a martingale, which gives the probability of reaching $k$ and, by the geometric number of returns, the expected number of visits to $k$. Dividing by the exit rate $k(\rho + k - 1)/2$ gives the expected time spent at each $k$, and summing over $k$ gives the formula. The sum is finite, so $\tau_n$ is integrable and hence almost surely finite.

## Remarks

The chain is not stopped at $1$: when $\sigma > 0$ it branches again from one line at rate $\sigma$, and its long-run behaviour on $\{1, 2, \dots\}$ is [positive recurrence](asg-line-count-positive-recurrence-and-convergen.md). For $n = 2$ the formula gives $\mathbb{E}[\tau_2] = (e^{2\sigma} - 1 - 2\sigma)/(2\sigma^2)$, which tends to $1$, the mean coalescence time of two lines without selection, as $\sigma \to 0$; it grows exponentially in $\sigma$.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: §6.1.4, pp. 200–201, that the ancestral selection graph, with coalescence at rate $j(j - 1)/2$ and branching at rate $\sigma j$, ultimately coalesces to one line, which "can also be deduced from Theorem 3.10 for the ancestral recombination graph"; §3.4, pp. 102–105, Theorem 3.10, (3.16), the mean time $\mathbb{E}\tau_m$ for the line count with birth rate $k\rho/2$ and death rate $k(k - 1)/2$ started from $m > 1$, and its proof, a result of Griffiths (1991) as Durrett cites it. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter page ranges agree with the published edition (Chapter 3, pp. 83–124; Chapter 6, pp. 191–247).
