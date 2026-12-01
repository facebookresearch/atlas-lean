# Fubini extension and essential pairwise independence

Let $(I, \mathcal I, \lambda)$ be a probability space, the space of agents, and $(\Omega, \mathcal F, P)$ a probability space, the sample space. A probability space $(I \times \Omega, \mathcal W, Q)$ that extends the usual product space $(I \times \Omega, \mathcal I \otimes \mathcal F, \lambda \otimes P)$ is a *Fubini extension* of it if, for every real-valued $Q$-integrable function $g$ on $(I \times \Omega, \mathcal W)$:

- the function $g_i = g(i, \cdot)$ is $P$-integrable for $\lambda$-almost every $i \in I$, and $g_\omega = g(\cdot, \omega)$ is $\lambda$-integrable for $P$-almost every $\omega \in \Omega$;
- the functions $i \mapsto \int_\Omega g_i\, dP$ and $\omega \mapsto \int_I g_\omega\, d\lambda$ are integrable on $(I, \mathcal I, \lambda)$ and on $(\Omega, \mathcal F, P)$ respectively, and

$$\int_{I \times \Omega} g\, dQ = \int_I \Bigl(\int_\Omega g_i\, dP\Bigr) d\lambda = \int_\Omega \Bigl(\int_I g_\omega\, d\lambda\Bigr) dP.$$

Such an extension is written $(I \times \Omega, \mathcal I \boxtimes \mathcal F, \lambda \boxtimes P)$. An $\mathcal I \boxtimes \mathcal F$-measurable map $f$ from $I \times \Omega$ to a complete separable metric space $X$ is a *process*; its sections are $f_i = f(i, \cdot)$ on $\Omega$, for $i \in I$, and $f_\omega = f(\cdot, \omega)$ on $I$, for $\omega \in \Omega$. The process is *essentially pairwise independent* if for $\lambda$-almost every $i \in I$, for $\lambda$-almost every $j \in I$, the sections $f_i$ and $f_j$ are $\mathcal F$-measurable and independent random variables on $(\Omega, \mathcal F, P)$.

For the usual product measure itself, compare [Fubini's theorem](../iterated-integrals/integral-integral-swap.md), which concerns the iterated integrals of an integrable function on a product of s-finite measures. Section 2 of the source, and the work of Sun it cites, study processes on such extensions; this page states no such result.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Duffie and Y. Sun, "Existence of independent random matching", *The Annals of Applied Probability* 17(1):386–419, 2007, <https://doi.org/10.1214/105051606000000673>: Section 2.1 (Definitions 2.1 and 2.2 and footnote 8) and Section 2.2 (Definition 2.3 and Theorem 2.4). The source writes $g_\omega = f(\cdot, \omega)$ in Definition 2.1, a misprint for $g(\cdot, \omega)$.
