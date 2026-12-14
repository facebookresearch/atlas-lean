# Failure probability of a bounded number of uniform probes

Let $B$ be a finite subarray with $n$ slots and let $F$ be its fixed set of free slots.
Assume $\varepsilon = |F|/n > 0$, with the quotient taken in the reals and defined to be zero
when $n=0$. Thus $n>0$ and $\varepsilon \le 1$, since $|F|\le n$.
On a probability space, let a key make $k \ge 1$ measurable, mutually independent probes,
each uniform on $B$, while $B$ is unchanged. All $k$ probes hit occupied slots with probability
exactly $(1 - \varepsilon)^k \le e^{-\varepsilon k}$. Success within the first $k$ probes has
positive probability, and, conditioned on that success, the expected one-based index of the
first free probe is at most $\varepsilon^{-1}$.

## Proof sketch

The probes are independent and each hits a free slot with probability $\varepsilon$. The first
success index conditioned on success within $k$ probes has the geometric distribution on
$1,2,\ldots$ with parameter $\varepsilon$ conditioned to be at most $k$, so its mean is at most
$\varepsilon^{-1}$. Also, $1 - \varepsilon \le e^{-\varepsilon}$.

## Sources

- Martín Farach-Colton, Andrew Krapivin, William Kuszmaul, "Optimal Bounds for Open Addressing Without Reordering", FOCS (2024), arXiv:2501.02305.
