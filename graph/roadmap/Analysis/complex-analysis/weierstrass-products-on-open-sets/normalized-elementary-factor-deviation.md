# Nonnegative Taylor coefficients of the normalized elementary-factor deviation

**Lemma (Lebl, Lemma 8.2.3, proof).** For each integer $m\ge 0$, let $E_m$ be the elementary factor of index $m$. The quotient $(1-E_m(w))/w^{m+1}$, defined for $w\ne 0$, extends to an entire function $H_m$ whose Taylor coefficients at zero are nonnegative real numbers.

**Proof.** For $m=0$, the quotient is identically one off zero, so take $H_0$ to be the constant one. For $m\ge 1$, put $P_m(w)=\sum_{k=1}^m w^k/k$, so $E_m(w)=(1-w)\exp(P_m(w))$. The finite geometric sum gives $(1-w)P_m'(w)=1-w^m$. Differentiating therefore gives

$$(1-E_m)'(w)=w^m\exp(P_m(w)).$$

Write $\exp(P_m(w))=\sum_{j=0}^{\infty} b_j w^j$. Each $b_j$ is nonnegative: in the exponential series, every power of $P_m$ has nonnegative coefficients, and only finitely many powers contribute to a given coefficient because $P_m(0)=0$. Since $1-E_m(0)=0$, comparison of Taylor coefficients in the derivative identity gives

$$1-E_m(w)=w^{m+1}\sum_{j=0}^{\infty}\frac{b_j}{m+j+1}w^j.$$

The series on the right after the factor $w^{m+1}$ has infinite radius of convergence and gives the required extension.

## Depends on

- [Elementary factors for products with prescribed zeros](elementary-factor.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the exponential of $P_m$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.1, Definition 8.2.1 and the proof of Lemma 8.2.3, p. 200.
