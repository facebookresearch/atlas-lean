# Cyclotomic divisibility of normalized supersingular Frobenius polynomials

Let $q=p^n$, where $p$ is prime and $n$ is a positive integer. Let $E$ be a supersingular elliptic curve over $\mathbb{F}_q$ with Frobenius trace $t=q+1-\#E(\mathbb{F}_q)$. Set $P(T)=T^2-tT+q$ and $Q(T)=P(T\sqrt q)/q$, taking the positive square root. Let $Q_{\mathrm{sf}}$ be the monic polynomial obtained by taking each distinct complex root of $Q$ once, and let $\Phi_m(X)$ be the monic polynomial with simple roots precisely the complex numbers of multiplicative order $m$. Then $Q_{\mathrm{sf}}$ divides $\Phi_m(T^2)$ in $\mathbb{R}[T]$ for the following choice of $m$; the rows exhaust the possible traces.

$$
\begin{array}{ccl}
t & m & \text{Restriction on }q \\
0 & 2 & \text{none beyond the hypotheses} \\
\pm\sqrt q & 3 & q\text{ is a square} \\
\pm 2\sqrt q & 1 & q\text{ is a square} \\
\pm\sqrt{2q} & 4 & q\text{ is a power of }2 \\
\pm\sqrt{3q} & 6 & q\text{ is a power of }3
\end{array}
$$

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)

## Proof depends on

- [Supersingularity and divisibility of the Frobenius trace](../hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md)
- [Waterhouse's theorem on Frobenius traces](../point-counts-and-frobenius-traces/exists-is-elliptic-frobenius-trace-eq-if.md)

## Sources

- S. D. Galbraith, Mathematics of Public Key Cryptography, Cambridge University Press (2012), doi:10.1017/CBO9781139012843; extended and corrected version 2.0 (October 31, 2018), Section 9.11, Lemma 9.11.8, p. 190.
