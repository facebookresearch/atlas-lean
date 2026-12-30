# Phase-locked trajectories of a Kuramoto network

Let $V$ be a nonempty finite set of $n$ oscillators and $E$ a finite set of edges, where each edge $e$ runs from an oscillator $\mathrm{tail}(e)$ to an oscillator $\mathrm{head}(e)$; loops and parallel edges are allowed, and the network need not be connected. Let each edge $e$ have a real weight $\delta_e$, and let $A$ be the [coupling matrix](../../coupled-oscillators/edge-coupling-matrix.md) of these weights: $A_{ij}$ is the sum of $\delta_e$ over the edges $e$ joining $i$ and $j$, in either direction. For natural frequencies $\omega \in \mathbb R^V$, a solution of the Kuramoto network is a function $\theta : \mathbb R \to \mathbb R^V$ with

$$\dot\theta_i(t) = \omega_i + \sum_{j \in V} A_{ij}\sin\big(\theta_j(t) - \theta_i(t)\big) \qquad \text{for all } i \in V \text{ and } t \in \mathbb R,$$

where the right-hand side is the [vector field of the network](../../coupled-oscillators/kuramoto-network-field.md) at $\theta(t)$.

Let $\omega_{\mathrm{mean}} = \frac1n \sum_{i \in V} \omega_i$, and let $\tilde\omega$ be the [centered natural frequencies](../../coupled-oscillators/centered-frequencies.md) $\tilde\omega_i = \omega_i - \omega_{\mathrm{mean}}$. Let $B \in \mathbb R^{V \times E}$ be the [incidence matrix](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/oriented-incidence.md) of the network, with $+1$ at the head and $-1$ at the tail of each edge, and a zero column for a loop. Phases $\theta \in \mathbb R^V$ have the phase differences $x(\theta)_e = \theta_{\mathrm{head}(e)} - \theta_{\mathrm{tail}(e)}$ on the edges, and $D(x) = \mathrm{diag}(\sin x_e)$ is the [sine matrix](../../coupled-oscillators/phase-sine-matrix.md) of $x \in \mathbb R^E$.

1. Let $\theta$ be a solution whose phase differences $\theta_j(t) - \theta_i(t)$, for all $i, j \in V$, do not depend on $t$. Then every oscillator rotates at the mean natural frequency: $\theta_i(t) = \theta_i(0) + \omega_{\mathrm{mean}}\,t$ for all $i \in V$ and $t \in \mathbb R$. The phase differences $x = x(\theta(0))$ satisfy

    $$B\,D(x)\,\delta = \tilde\omega.$$

    For all $i, j \in V$, the time average of the cosine of the phase difference, which is the entry $R_{ij}$ of the functional pattern of the trajectory, exists and is

    $$\lim_{T \to \infty} \frac1T \int_0^T \cos\big(\theta_j(t) - \theta_i(t)\big)\,dt = \cos\big(\theta_j(0) - \theta_i(0)\big).$$

2. Conversely, let $\theta^0 \in \mathbb R^V$ be phases whose differences $x = x(\theta^0)$ satisfy $B\,D(x)\,\delta = \tilde\omega$. Then $\theta_i(t) = \theta^0_i + \omega_{\mathrm{mean}}\,t$ is a solution of the Kuramoto network, and its phase differences do not depend on $t$.

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Eq. (2), Results, Eqs. (3)–(4), and Methods, "Matrix form of Eq. (1) and phase-locked solutions", <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, for an undirected graph with edges $(i, j)$, $i < j$, oriented from $i$ to $j$, and the correlation coefficients $\rho_{ij} = \langle\cos(\theta_j(t) - \theta_i(t))\rangle_t$ of Eq. (2).
