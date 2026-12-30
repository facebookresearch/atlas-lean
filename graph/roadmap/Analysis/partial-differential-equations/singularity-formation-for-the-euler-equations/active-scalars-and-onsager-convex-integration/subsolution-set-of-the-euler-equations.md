# Subsolution set of the Euler equations

Let $\Omega \subset \mathbb{R}^n \times \mathbb{R}$ be a bounded open set. The *subsolution set* $X_0$ of $\Omega$ consists of the smooth fields $(v, u, q)$ on $\mathbb{R}^n \times \mathbb{R}$, with values in $\mathbb{R}^n$, in the space $\mathcal{S}_0^n$ of [symmetric trace-free matrices](symmetric-trace-free-matrices.md) and in $\mathbb{R}$, such that

- the support of $(v, u, q)$ is contained in $\Omega$;
- $\partial_t v + \operatorname{div} u + \nabla q = 0$ and $\operatorname{div} v = 0$ in the [weak form](weak-form-of-incompressibility-and-momentum-balance.md), with the momentum flux $u + q I_n$;
- $(v, u, q)$ takes values in the [open relaxation](open-relaxation-of-the-unit-speed-constraint.md) $U$ of the unit-speed constraint everywhere.

The last condition includes the points outside $\Omega$, where the fields are $0$. For $n \ge 2$, [zero is in $U$](zero-is-in-the-open-relaxation.md). As a definition, $X_0$ is empty when $\Omega$ is not open or not bounded.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Section 2 (Lemma 2.1) and Section 4 (Lemma 4.2), [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).
