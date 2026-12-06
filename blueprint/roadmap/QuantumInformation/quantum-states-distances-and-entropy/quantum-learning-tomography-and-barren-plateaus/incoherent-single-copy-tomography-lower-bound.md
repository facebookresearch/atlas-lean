# Lower bound for non-adaptive single-copy quantum state tomography

Non-adaptive single-copy tomography of rank-$r$ states on $\mathbb{C}^d$ to trace distance $\varepsilon$ needs $\Omega\bigl(dr^2/(\varepsilon^2 \ln(1/\varepsilon))\bigr)$ copies.

Let $\rho$ be an unknown density operator on $\mathbb{C}^d$ ($d \ge 2$) of rank at most $r \in \{1, \dots, d\}$, and let $\varepsilon \in (0, 1/4)$. An *incoherent (single-copy adaptive) tomography protocol* performs $n$ sequential POVMs $\mathcal{M}_1, \dots, \mathcal{M}_n$, where $\mathcal{M}_t$ acts on the $t$-th copy of $\rho$ alone and may be chosen adaptively as an arbitrary function of the earlier classical outcomes $x_1, \dots, x_{t-1}$ (a *non-adaptive* protocol fixes all $\mathcal{M}_t$ in advance), and outputs an estimate $\hat{\rho}$ with probability at least $2/3$.

(Haah–Harrow–Ji–Wu–Yu 2017, Theorem 4) Every non-adaptive single-copy tomography algorithm that learns arbitrary rank-$r$ density operators on $\mathbb{C}^d$ to trace distance $\frac{1}{2}\|\hat{\rho} - \rho\|_1 \le \varepsilon$ (which implies infidelity $1 - F(\hat{\rho}, \rho) \le \varepsilon$ by Fuchs–van de Graaf) with probability at least $2/3$ requires

$$
n = \Omega\!\left(\frac{d r^2}{\varepsilon^2 \ln(1/\varepsilon)}\right)
$$

copies.

## Proof sketch

For (1), Haah et al. construct a packing of rank-$r$ states near the maximally mixed state on an $r$-dimensional subspace and bound the accessible mutual information of any product measurement per copy via Weingarten second-moment estimates to obtain $I(X; \text{state}) \le O(n \varepsilon^2 \ln(1/\varepsilon) / r)$, forcing $n = \Omega(d r^2 / (\varepsilon^2 \ln(1/\varepsilon)))$.

## Depends on

- [Sample-efficient collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)

## Proof depends on

- [Second-moment Weingarten formula for unitary 2-designs](second-moment-weingarten-formula-for-unitary-2-designs.md)

## Sources

- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Theorem 4. <https://doi.org/10.1109/TIT.2017.2719044>
