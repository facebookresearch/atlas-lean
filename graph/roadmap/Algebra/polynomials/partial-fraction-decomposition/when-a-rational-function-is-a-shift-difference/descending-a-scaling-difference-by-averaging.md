# Descending a scaling difference by averaging

Let $E/K$ be a finite Galois extension of fields of characteristic zero,
$G=\operatorname{Gal}(E/K)$ and $q\in K^\times$. Let $f\in K(x)$ and suppose
$h\in E(x)$ satisfies $h(qx)-h(x)=f(x)$. Let each $\sigma\in G$ act on the
coefficients and fix $x$. Then

$$
g=\frac{1}{|G|}\sum_{\sigma\in G}\sigma(h)\in K(x),\qquad g(qx)-g(x)=f(x).
$$

No compatibility of the chosen pole representatives with the Galois action is needed.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md)
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)

## Proof depends on

- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md): coefficients fixed by every automorphism in the Galois group lie in $K$.
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md): substitution commutes with the coefficient action since $q$ is fixed.

## Expansion

Multiply the average by the product of the conjugates of a common denominator.
Check that both resulting polynomials are fixed coefficientwise.

## Sources

Derived by averaging over the finite Galois group. For comparison see Shaoshi Chen and Michael F. Singer, *Residues and Telescopers
for Rational Functions*, arXiv:1203.4200v1, §2.3, Proposition 2.10, p. 9.
