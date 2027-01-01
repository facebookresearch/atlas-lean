# The Euler equations as a differential inclusion

Let $n \ge 2$. Let $v$, $u$ and $q$ be functions on $\mathbb{R}^n \times \mathbb{R}$ with values in $\mathbb{R}^n$, in the space $\mathcal{S}_0^n$ of [symmetric trace-free matrices](symmetric-trace-free-matrices.md) and in $\mathbb{R}$, such that

$$
u = v \otimes v - \frac{1}{n}|v|^2 I_n \qquad \text{almost everywhere}.
$$

**Theorem.** The fields $(v, u, q)$ solve the linear system

$$
\partial_t v + \operatorname{div} u + \nabla q = 0, \qquad \operatorname{div} v = 0
$$

if and only if $v$ and the pressure $p := q - \frac{1}{n}|v|^2$ solve the incompressible Euler equations

$$
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = 0, \qquad \operatorname{div} v = 0.
$$

Both systems are read in the [weak form](weak-form-of-incompressibility-and-momentum-balance.md), the first with the momentum flux $u + q I_n$ and the second with $v \otimes v + p I_n$. So each side includes that $v$ and its flux are locally integrable. The fields need not be bounded.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Section 2 (Lemma 2.1) and Section 4 (Lemma 4.2), [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).
- The source assumes bounded fields. The statement without this assumption is proved here.
