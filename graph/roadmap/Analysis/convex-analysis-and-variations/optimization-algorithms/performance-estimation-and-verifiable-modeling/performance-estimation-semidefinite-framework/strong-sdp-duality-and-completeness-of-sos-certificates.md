# Strong SDP duality and completeness of sum-of-squares PEP certificates

When the primal PEP semidefinite program satisfies Slater's condition and has finite optimal value, strong conic duality holds with dual attainment: the exact worst-case convergence rate equals the dual optimal value and is certified by a finite sum-of-squares algebraic proof.

Let $0 \le \mu < L < \infty$, let $N \ge 1$, let $D > 0$, and suppose the primal PEP semidefinite program (P-PEP) for an $N$-step FSLFOM has finite optimal value $\operatorname{val}(\text{P-PEP}) < +\infty$ and satisfies Slater's condition (admitting $(G_0, F_0)$ with $G_0 \succ 0$ and all inequality constraints strictly satisfied). Then:

$$
w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d) = \operatorname{val}(\text{P-PEP}) = \operatorname{val}(\text{D-PEP}) \qquad \forall d \ge N + 2,
$$

and the dual infimum in (D-PEP) is attained by an optimal pair $(\lambda^\star, \tau^\star)$ with $\lambda^\star \ge 0$, $\tau^\star \ge 0$, and $S(\lambda^\star, \tau^\star) \succeq 0$.

Consequently, sum-of-squares combinations of the Taylor–Hendrickx–Glineur interpolation inequalities are **complete** for worst-case analysis of FSLFOMs on $\mathcal{F}_{\mu, L}$: every tight worst-case rate bound $\mathcal{P} \le \tau^\star D$ admits an exact finite sum-of-squares proof certificate of the form $\tau^\star \mathcal{I} - \mathcal{P} = \sum_{i \neq j} \lambda_{ij}^\star Q_{ij} + \sum_{r=1}^k \|P v_r\|^2 \ge 0$. Proof follows by applying conic strong duality for the self-dual positive semidefinite cone $\mathbb{S}^{N+2}_+$ together with exactness of the SDP lifting for $d \ge N + 2$ and the dual SOS certificate theorem.

## Depends on

- [Exactness of the PEP SDP without dimension relaxation](exactness-without-dimension-relaxation.md)
- [Slater's condition for the primal PEP semidefinite program](slater-condition-for-pep-sdp.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](dual-pep-weak-duality-and-sos-proof-certificate.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Proof depends on

- [Exactness of the PEP SDP without dimension relaxation](exactness-without-dimension-relaxation.md)
- [Slater's condition for the primal PEP semidefinite program](slater-condition-for-pep-sdp.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](dual-pep-weak-duality-and-sos-proof-certificate.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 6, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization*, SIAM, 2001, Theorem 2.4.1 (Conic Duality Theorem), [doi:10.1137/1.9780898718829](https://doi.org/10.1137/1.9780898718829).
