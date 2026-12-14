# Rothstein–Trager residue criterion over a monomial extension

Let $(F,\delta)$ be a differential field of characteristic $0$ with constant field $C$, and let $\theta$ be transcendental over $F$ with $\delta\theta\in F[\theta]$ and $C_{F(\theta)}=C$. Let $A,Q\in F[\theta]$ satisfy $\gcd(A,Q)=1$, $\deg_\theta A<\deg_\theta Q$, and let $Q$ be normal and squarefree. For a new constant indeterminate $z$, define

$$
R(z)=\operatorname{Res}_{\theta}(Q,A-z\,\delta Q)\in F[z].
$$

Every root of $R$ is constant if and only if there are constants $c_i\in\overline C$ and nonzero polynomials $v_i\in(\overline C F)[\theta]$ such that

$$
\frac{A}{Q}-\sum_i c_i\frac{\delta v_i}{v_i}\in(\overline C F)[\theta].
$$

## Depends on

- [Normal and special denominators in monomial Hermite reduction](monomial-normal-special-hermite-reduction.md)

## Proof depends on

- [Rothstein–Trager and Lazard–Rioboo–Trager logarithmic integration theorem](rothstein-trager-logarithmic-integration.md)

## Proof

Squarefree factorization of $R$ and coefficientwise differentiation isolate its constant-root factors. Suppose every root is constant. For each distinct root $c_i$, the polynomial greatest common divisor $\gcd(Q,A-c_i\delta Q)$ recovers $v_i$; subtracting the resulting logarithmic derivatives leaves a polynomial in $\theta$.

Conversely, suppose that $A/Q-\sum_ic_i\,\delta v_i/v_i$ is a polynomial in $\theta$ with constants $c_i$. The roots of $R$ are the differential residues of $A/Q$, the values of $A/\delta Q$ at the zeros of $Q$. At each of these normal poles a logarithmic derivative $\delta v/v$ has an integral differential residue, the order of $v$ there. So each residue of $A/Q$ is a linear combination of the constants $c_i$ with integer coefficients, hence constant.

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 4 (§4.4) and Chapter 5 (§5.6), <https://doi.org/10.1007/b138171>.
