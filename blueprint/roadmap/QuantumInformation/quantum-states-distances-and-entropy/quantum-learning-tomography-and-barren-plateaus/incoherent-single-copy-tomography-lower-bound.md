# Lower bound for single-copy (incoherent) quantum state tomography

Any quantum state tomography algorithm restricted to single-copy (incoherent) measurements—even with arbitrary classical adaptivity between copies—requires $\Omega(d^3 / \varepsilon^2)$ copies to learn a general $d$-dimensional state to trace distance $\varepsilon$, strictly separating incoherent from collective measurements ($\Theta(d^2 / \varepsilon^2)$) by a factor of $d$.

Let $\rho$ be an unknown density operator on $\mathbb{C}^d$ ($d \ge 2$) of rank at most $r \in \{1, \dots, d\}$, and let $\varepsilon \in (0, 1/4)$. An *incoherent (single-copy adaptive) tomography protocol* performs $n$ sequential POVMs $\mathcal{M}_1, \dots, \mathcal{M}_n$, where $\mathcal{M}_t$ acts on the $t$-th copy of $\rho$ alone and may be chosen adaptively as an arbitrary function of the earlier classical outcomes $x_1, \dots, x_{t-1}$, and outputs an estimate $\hat{\rho}$ with probability at least $2/3$.

**(1) Non-adaptive single-copy lower bound for rank-$r$ states.** (Haah–Harrow–Ji–Wu–Yu 2017, Theorem 3) Every non-adaptive single-copy tomography algorithm that learns arbitrary rank-$r$ density operators on $\mathbb{C}^d$ to trace distance $\frac{1}{2}\|\hat{\rho} - \rho\|_1 \le \varepsilon$ (which implies infidelity $1 - F(\hat{\rho}, \rho) \le \varepsilon$ by Fuchs–van de Graaf) with probability at least $2/3$ requires

$$
n = \Omega\!\left(\frac{d r^2}{\varepsilon^2 \ln(1/\varepsilon)}\right)
$$

copies.

**(2) Adaptive single-copy lower bound for full-rank states.** (Chen–Huang–Li–Liu–Sellke 2023, Theorem 1.1) Adaptivity provides no asymptotic speedup for full-state tomography of general $d$-dimensional states: every adaptive single-copy protocol learning arbitrary density operators on $\mathbb{C}^d$ to trace distance $\varepsilon \in (0, 1/4)$ with probability at least $2/3$ requires

$$
n = \Omega\!\left(\frac{d^3}{\varepsilon^2}\right)
$$

copies, establishing a $\Theta(d)$ separation between single-copy measurements without quantum memory and collective measurements across copies.

## Proof sketch

For (1), Haah et al. construct a packing of rank-$r$ states near the maximally mixed state on an $r$-dimensional subspace and bound the accessible mutual information of any product measurement per copy via Weingarten second-moment estimates to obtain $I(X; \text{state}) \le O(n \varepsilon^2 \ln(1/\varepsilon) / r)$, forcing $n = \Omega(d r^2 / (\varepsilon^2 \ln(1/\varepsilon)))$. For (2), Chen–Huang–Li–Liu–Sellke consider a Gaussian-unitary-ensemble prior $\rho_G = \frac{1}{d}(I + c\varepsilon\, G / \sqrt{d})$ over traceless Hermitian perturbations and model an adaptive single-copy protocol as a depth-$n$ decision tree; rather than testing against $I/d$ (which costs only $\Theta(d^{3/2}/\varepsilon^2)$), they track the posterior covariance ("tilt") of $G$ along the decision tree via a martingale potential, proving that each rank-$1$ measurement reduces the posterior trace-distance error by at most $O(\varepsilon^2 / d^3)$ in expectation, so $n = \Omega(d^3 / \varepsilon^2)$ copies are required to localize $\rho_G$ to trace distance $\varepsilon$.

## Depends on

- [Sample-optimal collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Chen-Cotler-Huang-Li: shadow tomography without quantum memory needs many samples](../classical-shadows-and-shadow-tomography/shadow-tomography-without-quantum-memory-lower-bound.md)

## Proof depends on

- [Unitary t-designs and the 2-design Weingarten integration formula](unitary-t-designs-and-weingarten-integration.md)
- [Chen-Cotler-Huang-Li: shadow tomography without quantum memory needs many samples](../classical-shadows-and-shadow-tomography/shadow-tomography-without-quantum-memory-lower-bound.md)

## Sources

- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Theorem 3. <https://doi.org/10.1109/TIT.2017.2719044>
- S. Chen, B. Huang, J. Li, A. Liu and M. Sellke, *When does adaptivity help for quantum state learning?*, Proc. 64th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2023), 391–404, Theorem 1.1. <https://doi.org/10.1109/FOCS57990.2023.00029>
