# Common powers of the roots of a supersingular Frobenius polynomial

Let $q=p^n$ with $p$ prime and $n\ge 1$ an integer. Let $E$ be a supersingular
elliptic curve over $\mathbb F_q$: the only geometric point killed by $p$ is
the origin. Set
$t=q+1-\#E(\mathbb F_q)$ and $P_E(T)=T^2-tT+q$.

Exactly one column of the following table gives $t^2$. Choose the integer
$m$ in that column.

$$
\begin{array}{c|ccccc}
t^2 & 4q & 0 & q & 2q & 3q \\
m   & 1 & 2 & 3 & 4 & 6
\end{array}
$$

The column for $m=3$ requires $q$ to be a square, the one for $m=4$
requires $p=2$, and the one for $m=6$ requires $p=3$.

There is a single integer $s$ such that $s^2=q^m$ and $\alpha^m=s$ for
**every** complex root $\alpha$ of $P_E$. In the first column the root
$t/2$ occurs twice and $s=t/2$. In all other columns, with $\sqrt q$ the
positive real square root and $\Phi_m$ the $m$th cyclotomic polynomial,

$$
q^{-1}P_E(\sqrt q\,T)\mid\Phi_m(T^2)\quad\text{in }\mathbb C[T].
$$

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)
- [The quadratic relation for Frobenius](frobenius-quadratic-relation.md), for the polynomial $P_E$
- [Cyclotomic polynomial over $\mathbb C$](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)

## Proof depends on

- [Supersingularity and divisibility of the Frobenius trace](../hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md), for $p\mid t$
- [Waterhouse's theorem on Frobenius traces](../point-counts-and-frobenius-traces/exists-is-elliptic-frobenius-trace-eq-if.md), for the remaining trace cases once the coprime case is excluded

## Sources

- ATLAS, *Supersingular curves have small embedding degree* (`af_2b9579a8f8d1a1b35d87e9d0`), statement and Expansion, for the trace cases, cyclotomic factors and common powers. The references there for the trace criterion and the factors are S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, extended and corrected version 2.0, Theorem 9.11.2 and Lemma 9.11.8 (not read; unverified).
