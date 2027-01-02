# Period and preperiod under a finite-field Chebyshev map

Let $q$ be a prime power and $n\ge1$ an integer. Use the monic first-kind Chebyshev polynomial $T_n\in\mathbb Z[X]$ characterized by the Laurent polynomial identity

$$
T_n(Z+Z^{-1})=Z^n+Z^{-n}.
$$

Reduce its coefficients in $\mathbb F_q$ and iterate its value map on $\mathbb F_q$. For $a\in\mathbb F_q$, let $\operatorname{pper}(a)$ be the least number of iterations needed to reach a periodic point, and $\operatorname{per}(a)$ the length of the cycle reached. In particular, the period refers to that cycle even if $a$ itself is not on it.

In $\mathbb F_{q^2}^{\times}$ put $H=\{z:z^{q+1}=1\}$. Choose $\alpha\in\mathbb F_q^{\times}\cup H$ with $a=\eta(\alpha)$, where $\eta(z)=z+z^{-1}$. Factor the multiplicative order of $\alpha$ as $ud$, with $u,d\ge1$, $\gcd(d,n)=1$, and every prime divisor of $u$ dividing $n$. Thus $d$ retains precisely the prime powers of the order supported away from $n$.

Then the two lengths are

$$
\begin{aligned}
\operatorname{per}(a)&=\min\{\ell\ge1:n^\ell\equiv 1\ \text{or}\ -1\pmod d\},\\
\operatorname{pper}(a)&=\min\{k\ge0:u\mid n^k\}.
\end{aligned}
$$

The first minimum is the order of $n$ modulo $d$ **up to sign**; for $d=1$ it is $1$. The second includes $k=0$. In particular, $a$ is periodic if and only if $\gcd(\operatorname{ord}(\alpha),n)=1$.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) and [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), for the field and the multiplicative order taken in its quadratic extension.
- [Multiplicative order modulo $n$](../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/primitive-roots-modulo-prime-powers/mul-ord-mod.md) describes ordinary order in a unit group. Qureshi–Panario use its quotient by $\{1,-1\}$ for the cycle length (§II, v1, p. 3).
- [Preperiodic point of a given type](../../../../Dynamics/topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md), for the repeated-iterate condition; the lengths here are the minimal ones, not arbitrary witnesses.

## Proof depends on

- Qureshi–Panario, §III.A (v1, pp. 6–7): $\eta$ maps onto $\mathbb F_q$, its fibers are inversion orbits, and $T_n(\eta(z))=\eta(z^n)$.
- Proposition 11 (v1, pp. 12–13) uses the $n$-decomposition of the order and the minimality of the two orbit lengths. Corollary 1 (p. 13) uses the zero-preperiod case.

## Expansion

Formalize the two minima in Proposition 11 with their different lower limits, then the periodic-point criterion of Corollary 1.

## Sources

- C. Qureshi and D. Panario, [*The graph structure of Chebyshev polynomials over finite fields and applications*](https://doi.org/10.1007/s10623-018-0545-7), *Designs, Codes and Cryptography* **87** (2019), nos. 2–3, 393–416. Locators for [arXiv:1803.06539v1](https://arxiv.org/pdf/1803.06539v1): normalization and order conventions on p. 3, lift on pp. 6–7, Proposition 11 on pp. 12–13 and Corollary 1 on p. 13. The authors credit T. A. Gassert for the earlier prime-index case (pp. 3, 12).
