# Synchrony stability of weakly coupled neural oscillators on a structural connectome

For identical neural oscillators weakly coupled across an undirected structural connectome, linearization around zero-lag synchrony is governed by the connectome graph Laplacian scaled by the local slope of the neural phase-interaction function.

**Theorem.** Consider $N \ge 2$ identical $T$-periodic neural oscillators with $T$-periodic interaction function $H \in C^1(\mathbb{R}/T\mathbb{Z})$, coupled across a weighted undirected connected structural connectome $W = (W_{ij}) \ge 0$ with combinatorial Laplacian $L = D - W$ (eigenvalues $0 = \mu_1 < \mu_2 \le \dots \le \mu_N$), obeying the averaged phase-reduced network equations ($\varepsilon > 0$):

$$
\frac{d\theta_i}{dt} = 1 + \varepsilon \sum_{j=1}^N W_{ij}\, H(\theta_j - \theta_i - \tau_{ij}) \qquad (i = 1, \dots, N),
$$

where $\tau_{ij} = d_{ij} / v_{\mathrm{cond}} \ge 0$ are tract-length conduction time lags. In the zero-lag regime ($\tau_{ij} = 0$) assuming $H(0) = 0$ (or uniform nodal strength $d_i \equiv d$ so every node shares the same frequency shift $\varepsilon H(0) d$), the synchronous manifold $\theta_1 = \dots = \theta_N$ is invariant with transverse linearization Jacobian $-\varepsilon H'(0)\, L$; hence synchrony is locally exponentially stable if $H'(0) > 0$ with linearized transverse convergence rate $\varepsilon H'(0)\,\mu_2 > 0$, and unstable if $H'(0) < 0$. With heterogeneous delays $\tau_{ij} > 0$, exact zero-lag synchrony persists if and only if $\sum_{j=1}^N W_{ij} H(-\tau_{ij})$ is independent of $i$, so unequal weighted interaction sums preclude exact synchrony.

## Depends on

- [Axonal conduction-delay phase shift in weakly coupled neural oscillators](conduction-delay-phase-lag-shift-in-oscillators.md)
- [Weighted Laplacian of a multigraph](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Pos Semidef Laplacian](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)
- [Rank Laplacian add Card connected Compon](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/rank-laplacian-add-card-connected-compon.md)

## Proof depends on

- [Axonal conduction-delay phase shift in weakly coupled neural oscillators](conduction-delay-phase-lag-shift-in-oscillators.md)
- [Weighted Laplacian of a multigraph](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Pos Semidef Laplacian](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)
- [Rank Laplacian add Card connected Compon](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/rank-laplacian-add-card-connected-compon.md)
- [Complex Kuramoto order parameter](../../../../../physiology/endocrine-feedback/mathematical-homeostasis/circadian-pacemaker-models/order-parameter.md)
- [Synchrony](../../../../../physiology/endocrine-feedback/mathematical-homeostasis/circadian-pacemaker-models/synchrony.md)

## Expansion

1. Verify invariance of the synchronous solution $\theta_i(t) = (1 + \varepsilon c)t$ under $H(0) = 0$ (with $c = 0$) or uniform strength $d_i \equiv d$ (with $c = H(0)d$), and compute the transverse Jacobian $-\varepsilon H'(0) L$.
2. Show exponential transverse stability via the combinatorial Fiedler eigenvalue $\mu_2(L) > 0$ when $H'(0) > 0$ and instability when $H'(0) < 0$.
3. Formulate the perturbed phase-locked equilibrium problem and metastable order-parameter dynamics when $\sum_j W_{ij} H(-\tau_{ij})$ varies across regions.

   Evaluate [synchrony](../../../../../physiology/endocrine-feedback/mathematical-homeostasis/circadian-pacemaker-models/synchrony.md) at the radian phases $2\pi\theta_i/T$. This coherence observable is the modulus of the [complex Kuramoto order parameter](../../../../../physiology/endocrine-feedback/mathematical-homeostasis/circadian-pacemaker-models/order-parameter.md).

## Sources

- M. Breakspear, S. Heitmann, and A. Daffertshofer, "Generative models of cortical oscillations: neurobiological implications of the Kuramoto model," *Frontiers in Human Neuroscience* 4 (2010), 190. <https://doi.org/10.3389/fnhum.2010.00190>
- J. Cabral, E. Hugues, O. Sporns, and G. Deco, "Role of local network oscillations in resting-state functional connectivity," *NeuroImage* 57(1) (2011), 130–139. <https://doi.org/10.1016/j.neuroimage.2011.04.010>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 8. <https://doi.org/10.1007/978-0-387-87708-2>
