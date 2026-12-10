# Frobenius algebras and WDVV associativity equations from CohFTs

For any CohFT $\Omega$ with flat unit $\mathbf{1} \in V$, the genus-$0$ primary potential $\Phi_0(t)$ defines a family of commutative associative unital Frobenius algebras $(V, \eta, \bullet_t, \mathbf{1})$ whose structure constants obey the Witten–Dijkgraaf–Verlinde–Verlinde (WDVV) partial differential equations.

Let $\{e_1, \dots, e_N\}$ be a basis of $V$ with $e_1 = \mathbf{1}$, metric entries $\eta_{\alpha\beta} = \eta(e_\alpha, e_\beta)$, inverse matrix $(\eta^{\alpha\beta})$, and linear coordinates $t = \sum_{\alpha=1}^N t^\alpha e_\alpha$. Define the **genus-$0$ primary potential** as a formal power series in $(t^1, \dots, t^N)$:

$$\Phi_0(t) := \sum_{n \ge 3} \frac{1}{n!} \int_{\overline{\mathcal{M}}_{0,n}} \Omega_{0,n}(t, \dots, t),$$

and denote partial derivatives by $\Phi_{\alpha\beta\gamma}(t) := \frac{\partial^3 \Phi_0}{\partial t^\alpha \partial t^\beta \partial t^\gamma}$. Define the **quantum product** on $V$ at $t$ by

$$e_\alpha \bullet_t e_\beta := \sum_{\gamma, \delta = 1}^N \Phi_{\alpha\beta\gamma}(t) \, \eta^{\gamma\delta} e_\delta.$$

**Theorem (Kontsevich–Manin 1994).** The flat-unit axiom yields $\Phi_{1\alpha\beta}(t) = \eta_{\alpha\beta}$ (so $\mathbf{1}$ is the multiplicative unit for $\bullet_t$), symmetry gives commutativity and Frobenius invariance $\eta(u \bullet_t v, w) = \eta(u, v \bullet_t w)$, and integrating $\Omega_{0,n}$ against the WDVV boundary relation on $\overline{\mathcal{M}}_{0,4}$ via the separating splitting axiom implies the **WDVV associativity equations** for all $1 \le \alpha, \beta, \gamma, \delta \le N$:

$$\sum_{\mu, \nu = 1}^N \Phi_{\alpha\beta\mu}(t) \, \eta^{\mu\nu} \Phi_{\nu\gamma\delta}(t) = \sum_{\mu, \nu = 1}^N \Phi_{\alpha\gamma\mu}(t) \, \eta^{\mu\nu} \Phi_{\nu\beta\delta}(t),$$

which is equivalent to associativity $(e_\alpha \bullet_t e_\beta) \bullet_t e_\gamma = e_\alpha \bullet_t (e_\beta \bullet_t e_\gamma)$.

As a classical enumerative specialization, applying WDVV to the rank-$3$ potential of $\mathbb{P}^2$ yields Kontsevich's recursion $N_d = \sum_{d_1 + d_2 = d} N_{d_1} N_{d_2}\bigl(d_1^2 d_2^2 \binom{3d-4}{3d_1-2} - d_1^3 d_2 \binom{3d-4}{3d_1-1}\bigr)$ giving $N_1 = 1, N_2 = 1, N_3 = 12, N_4 = 620, N_5 = 87304$.

## Depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)

## Proof depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Boundary expression for $\psi_i$ and WDVV relations on $\overline{\mathcal{M}}_{0,n}$](../tautological-ring/genus-zero-psi-and-wdvv-boundary-relations.md)

## Sources

- M. Kontsevich and Y. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative geometry*, Comm. Math. Phys. 164 (1994), §3–§5, Theorem 3.1, pp. 534–551, [https://doi.org/10.1007/BF02101490](https://doi.org/10.1007/BF02101490).
- Y. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, AMS Colloquium Publications 47, AMS, 1999, Chapter I, §1–§2, pp. 17–34, [https://doi.org/10.1090/coll/047](https://doi.org/10.1090/coll/047).
