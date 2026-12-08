# Local subcriticality and abstract fixed-point theorem in regularity structures

For any locally subcritical semilinear SPDE, the regularity structure has only finitely many symbols below any homogeneity threshold, and the lifted equation $U = \mathcal{P} u_0 + (\mathcal{K}_{\bar{\gamma}} + R_\gamma \mathcal{R})(\mathbf{1}_+ F(U))$ admits a unique local fixed point in $\mathcal{D}^{\gamma, \eta}$ that is locally Lipschitz in $(u_0, Z)$ on $[0, T]$ for $T < T^*$.

Consider a formal semilinear SPDE $\mathcal{L} u = F(u, \nabla u, \dots, \xi)$ where $\mathcal{L}$ is a linear differential operator with $\beta$-regularizing Green's kernel $K + R$ ($R$ smooth). The equation is **locally subcritical** (super-renormalizable) if assigning formal homogeneity $|\Xi| = \alpha_0$ to the noise $\xi$ and $|\mathcal{I}(\tau)| = |\tau| + \beta$ to convolution yields a rule whose generated set of formal symbols $A$ is bounded below and locally finite (equivalently, every nonlinear term has strictly higher formal regularity than the noise $\Xi$ when compared against the linear solution $\mathcal{I}(\Xi)$).

**Theorem (Hairer's abstract fixed-point theorem).** Let $F : \mathcal{D}^{\gamma, \eta}(V, \Gamma) \to \mathcal{D}^{\bar{\gamma}, \bar{\eta}}(\bar{V}, \Gamma)$ be a strongly locally Lipschitz abstract nonlinearity on sectors $V$ (of regularity $\zeta$) and $\bar{V}$ (of regularity $\bar{\zeta} := \min\{\alpha \in A : \bar{V}_\alpha \neq \{0\}\}$) with $\gamma > 0$, $\bar{\gamma} > 0$, $\bar{\gamma} + \beta > \gamma$, $(\bar{\eta} \wedge \bar{\zeta}) + \beta > \eta$, and $\bar{\eta} \wedge \bar{\zeta} > -\mathfrak{s}_0$. For any admissible model $Z = (\Pi, \Gamma)$ and initial datum $u_0 \in \mathcal{C}^\eta$ (with polynomial heat extension $\mathcal{P} u_0 \in \mathcal{D}^{\gamma, \eta}$):

1. there exists a strictly positive maximal time $T^* = T^*(u_0, Z) \in (0, \infty]$ and a unique solution $U \in \mathcal{D}^{\gamma, \eta}_T(\Gamma)$ for every $T < T^*$ of the abstract fixed-point equation

$$
U = \mathcal{K}_{\bar{\gamma}}\bigl(\mathbf{1}_+ F(U)\bigr) + R_\gamma \mathcal{R}\bigl(\mathbf{1}_+ F(U)\bigr) + \mathcal{P} u_0,
$$

where $R_\gamma$ lifts convolution with the smooth remainder $R$ to its order-$\gamma$ polynomial Taylor jet in $\mathcal{D}^{\gamma, \eta}$;
2. the maximal existence time $T^*$ is lower semicontinuous in $(u_0, Z)$, and for every fixed $T < T^*$ the solution map $(u_0, Z) \mapsto (U, \mathcal{R} U)|_{[0, T]}$ is locally Lipschitz continuous.

## Depends on

- [Multilevel Schauder theorem for singular kernels on modelled distributions](multilevel-schauder-theorem-for-singular-kernels.md)

## Proof depends on

- [Multilevel Schauder theorem for singular kernels on modelled distributions](multilevel-schauder-theorem-for-singular-kernels.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 7.2 (Theorem 7.8) and Section 8.3 (Definition 8.9), [Springer](https://doi.org/10.1007/s00222-014-0505-4).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), Chapter 14, Theorem 14.15, [Springer](https://doi.org/10.1007/978-3-030-41556-3).
