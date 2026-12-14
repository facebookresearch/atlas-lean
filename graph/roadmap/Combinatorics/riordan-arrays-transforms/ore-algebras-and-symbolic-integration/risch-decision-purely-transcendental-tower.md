# Risch decision procedure for a purely transcendental elementary tower

Let $K$ be a computable field of characteristic $0$ with effective arithmetic, polynomial factorization, and linear-independence testing over $\mathbb Q$ in $\overline K$. Let

$$
K(x)=F_0\subset F_1\subset\cdots\subset F_m=F,
\qquad F_i=F_{i-1}(\theta_i),
$$

be a purely transcendental elementary differential tower with constant field $C_F=K$, where each $\theta_i$ is logarithmic or exponential over $F_{i-1}$. Given $f\in F$, it is decidable whether $f$ has an elementary antiderivative over $\overline K F$. When one exists, the recursive Risch algorithm computes $v_0\in F$, constants $c_1,\dots,c_s\in\overline K$, and $u_1,\dots,u_s\in(\overline K F)^\times$ such that

$$
f=\delta v_0+\sum_{j=1}^s c_j\frac{\delta u_j}{u_j}.
$$

At each level, generalized Hermite reduction and the monomial Rothstein–Trager criterion remove the normal denominator. A logarithmic generator reduces the remaining decision to recursive integration and limited integration over $F_{i-1}$, while an exponential generator reduces it to Risch differential equations over $F_{i-1}$. Induction on the tower height therefore terminates at rational-function integration over $K(x)$.

## Depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)
- [Rothstein–Trager residue criterion over a monomial extension](monomial-rothstein-trager-residue-criterion.md)
- [Limited integration in an elementary differential tower](limited-integration-elementary-tower.md)
- [Decision procedure for the Risch differential equation](risch-differential-equation-decision.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Proof depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)
- [Rothstein–Trager residue criterion over a monomial extension](monomial-rothstein-trager-residue-criterion.md)
- [Limited integration in an elementary differential tower](limited-integration-elementary-tower.md)
- [Decision procedure for the Risch differential equation](risch-differential-equation-decision.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Sources

- R. H. Risch, "The problem of integration in finite terms," *Trans. Amer. Math. Soc.* 139 (1969), 167–189, <https://doi.org/10.1090/S0002-9947-1969-0237477-8>.
- R. H. Risch, "The solution of the problem of integration in finite terms," *Bull. Amer. Math. Soc.* 76 (1970), 605–608, <https://doi.org/10.1090/S0002-9904-1970-12454-5>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 5 (§§5.8–5.9), Chapter 6, and Chapter 7 (§§7.1–7.2), <https://doi.org/10.1007/b138171>.
