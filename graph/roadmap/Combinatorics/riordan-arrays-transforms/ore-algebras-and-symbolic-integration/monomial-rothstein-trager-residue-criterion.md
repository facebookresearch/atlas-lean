# Rothstein–Trager residue criterion over a monomial extension

Let $(F,\delta)$ be a differential field of characteristic $0$ with constant field $C$, and let $\theta$ be transcendental over $F$ with $\delta\theta\in F[\theta]$ and $C_{F(\theta)}=C$. Let $A,Q\in F[\theta]$ satisfy $\gcd(A,Q)=1$, $\deg_\theta A<\deg_\theta Q$, and let $Q$ be normal and squarefree. For a new constant indeterminate $z$, define

$$
R(z)=\operatorname{Res}_{\theta}(Q,A-z\,\delta Q)\in F[z].
$$

The normal fraction $A/Q$ is a finite sum of logarithmic derivatives

$$
\frac{A}{Q}=\sum_i c_i\frac{\delta v_i}{v_i},
\qquad c_i\in\overline C,\quad v_i\in(\overline C F)[\theta]^\times,
$$

if and only if every root of $R$ is constant. When this holds, the constant roots $c_i$ and the polynomial greatest common divisors $\gcd(Q,A-c_i\delta Q)$ recover the logarithmic factors $v_i$; subtracting their logarithmic derivatives removes the normal denominator and leaves only the special-denominator part for the recursive integration step.

## Depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)
- [Rothstein–Trager and Lazard–Rioboo–Trager logarithmic integration theorem](rothstein-trager-logarithmic-integration.md)

## Proof depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)
- [Rothstein–Trager and Lazard–Rioboo–Trager logarithmic integration theorem](rothstein-trager-logarithmic-integration.md)

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 4 (§4.4) and Chapter 5 (§5.6), <https://doi.org/10.1007/b138171>.
