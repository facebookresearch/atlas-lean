# Risch decision procedure for a purely transcendental elementary tower

Let $K$ be a computable field of characteristic $0$ with effective arithmetic, polynomial factorization, and linear-independence testing over $\mathbb Q$ in $\overline K$. Let

$$
K(x)=F_0\subset F_1\subset\cdots\subset F_m=F,
\qquad F_i=F_{i-1}(\theta_i),
$$

be a purely transcendental elementary differential tower with $\delta x=1$ and constant field $C_F=K$, where each $\theta_i$ is logarithmic or exponential over $F_{i-1}$. Given $f\in F$, it is decidable whether $f$ has an elementary antiderivative over $\overline K F$. When one exists, the recursive Risch algorithm computes $v_0\in F$, constants $c_1,\dots,c_s\in\overline K$, and $u_1,\dots,u_s\in(\overline K F)^\times$ such that

$$
f=\delta v_0+\sum_{j=1}^s c_j\frac{\delta u_j}{u_j}.
$$

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)
- [Rothstein–Trager residue criterion over a monomial extension](monomial-rothstein-trager-residue-criterion.md)
- [Limited integration in an elementary differential tower](limited-integration-elementary-tower.md)
- [Risch differential equation in an elementary differential tower](risch-differential-equation-decision.md)
- [Risch structure theorems for elementary differential towers](risch-structure-theorems-elementary-towers.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Proof

At each level, generalized Hermite reduction leaves the normal part with a squarefree denominator. If this part is nonzero, apply the monomial Rothstein–Trager criterion: if any root of the residue resultant is not constant, reject the input. Otherwise subtract the corresponding constant multiples of logarithmic derivatives to remove the normal denominator. A logarithmic generator reduces the remaining decision to recursive integration and limited integration over $F_{i-1}$, while an exponential generator reduces it to parametric Risch differential equations and logarithmic-derivative problems over $F_{i-1}$. The structure theorems settle the dependencies among the tower generators. These problems are decided together by induction on the tower height, terminating at rational-function integration over $K(x)$.

## Sources

- R. H. Risch, "The problem of integration in finite terms," *Trans. Amer. Math. Soc.* 139 (1969), 167–189, <https://doi.org/10.1090/S0002-9947-1969-0237477-8>.
- R. H. Risch, "The solution of the problem of integration in finite terms," *Bull. Amer. Math. Soc.* 76 (1970), 605–608, <https://doi.org/10.1090/S0002-9904-1970-12454-5>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 5 (§§5.8–5.9), Chapter 6, Chapter 7 (§§7.1–7.3), and Chapter 9 (§9.3), <https://doi.org/10.1007/b138171>.
