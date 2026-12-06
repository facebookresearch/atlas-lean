# Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions

Let $f = \sum_{n \ge 1} a_n(f) q^n$, $q = e^{2\pi i \tau}$, be a [normalized newform](oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$:
a newform of weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the Hecke operators $T_p$ for
$p \nmid N$, with $a_1(f) = 1$. Let $L(f, s) = \sum_{n \ge 1} a_n(f) n^{-s}$, continued to $\mathbb{C}$ through the
entire function $\Lambda(f, s) = N^{s/2} (2\pi)^{-s} \Gamma(s) L(f, s)$, and let $\varepsilon(f) \in \{\pm 1\}$ be the sign
with $f(-1/(N\tau)) = -\varepsilon(f) N \tau^2 f(\tau)$, so that $\Lambda(f, 2 - s) = \varepsilon(f) \Lambda(f, s)$. Let $\lambda$
be the completely multiplicative function on the positive integers with $\lambda(p) = -1$ for every
prime $p$, and put $L(f \otimes \lambda, s) = \sum_{n \ge 1} a_n(f) \lambda(n) n^{-s}$.

Suppose that $L(f, s)$ has a zero of order at least $3$ at $s = 1$. Let $K$ be an imaginary quadratic
field of discriminant $-d$ with $d > 4$, $d$ prime to $N$, and quadratic character
$\chi = \left(\frac{-d}{\cdot}\right)$, and suppose that $\chi(-N) = 1$, that is, by
[twists by quadratic characters](quadratic-twist-of-newform.md), that the twist $f \otimes \chi$, a
normalized newform of weight $2$ and level $N d^2$, has sign $\varepsilon(f \otimes \chi) = \varepsilon(f)$. Put

$$\Psi(s) = L(f, s)\, L(f \otimes \lambda, s), \qquad G(s) = \frac{L(f \otimes \chi, s)}{L(f \otimes \lambda, s)}, \qquad M = \frac{N}{4\pi^2}.$$

Then $M$, $\Psi$ and $G$ satisfy the conditions (C1)–(C4) of
[Oesterlé's form of Goldfeld's criterion](../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion.md)
for $K$. Moreover, for every prime $p$ dividing $d$, the Euler factor of $G$ at $p$ (recomputed, see
below) is $G_p(s) = 1 + a_p(f) p^{-s} + p^{1 - 2s}$, so $G_p(1) = (1 + a_p(f) + p)/p$ and, as $|a_p(f)| \le 2\sqrt p$,

$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{2\sqrt p}{p + 1};$$

if moreover $a_p(f)$ is a rational integer, as when $f$ is the newform of an elliptic curve over
$\mathbb{Q}$, then

$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}.$$

The coefficients of a normalized newform are algebraic integers, not rational integers in general,
which is why the rounded bound needs that hypothesis.

This is Oesterlé's Proposition 2 of §4.1, the case $\gcd(d, N) = 1$. He writes
$G_p(1) = 1 + a_p(f) + p$ and $|G_p(1)| \ge 1 + p - \lfloor 2\sqrt p \rfloor$; with $G_p$ the Euler factor of (C2),
whose value at $s = 1$ is recomputed above, these hold after division by $p$, which is the form his
Théorème 1 uses. His §2.1 writes the functional equation as $\Lambda(f, 1 - s) = \varepsilon \Lambda(f, s)$; with this
normalization of $\Lambda$ the symmetry is $s \mapsto 2 - s$, as in condition (C3) and in Gross–Zagier (7.1).

His §4.2 extends the statement to discriminants not prime to $N$ with $\varepsilon(f \otimes \chi) = \varepsilon(f)$,
taking for $\Psi$ the Dirichlet series with the Euler factors of $L(f \otimes \chi, s)$ at the primes $p$ with
$p^2 \mid \gcd(N, d^2)$ and those of $L(f, s) L(f \otimes \lambda, s)$ at the others, $G(s) = L(f, s) L(f \otimes \chi, s)
\Psi(s)^{-1}$ and $M = \sqrt{N N_\chi}/(4\pi^2 d)$, $N_\chi$ being the level of $f \otimes \chi$. This page does not state
that case: as printed it violates (C1). For the form $f_1 = f_0 \otimes \chi_{-139}$ of level $37 \cdot 139^2$
of [Gross and Zagier's triple zero](../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md) and $d = 695 = 5 \cdot 139$,
the sign condition holds, $f_1 \otimes \chi = f_0 \otimes \chi_5$, and its coefficient at $139$ is
$a_{139}(f_0) \chi_5(139) = -4$ (the curve $E_0$ has $144$ points over $\mathbb{F}_{139}$), while the coefficient of
$\zeta(2s - 1)^2$ at $139$ is $0$.

## Depends on

- [Is Gamma0 Newform](oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](hecke-operators/hecke-operator.md), for the eigenform condition
- [Kronecker symbol](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$
- [Prime number](../../primes-primality/prime-number.md), for $\lambda$ and the Euler factors
- [Twists of weight-two newforms by quadratic characters](quadratic-twist-of-newform.md), for $f \otimes \chi$, its level and $\varepsilon(f \otimes \chi)$
- [Oesterlé's form of Goldfeld's class number criterion](../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion.md), for the conditions (C1)–(C4)

## Proof depends on

- [Euler product, Hecke eigenvalues and Fricke sign of a weight-two newform](newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign.md), for the properties of §2.1: the Euler product (2.1.1), the bound $|a_p(f)| \le 2\sqrt p$, the values of $a_p(f)$ for $p \mid N$, and the Fricke sign for squarefree $N$
- [Rapid decay of `Λ(f, ·)` in vertical strips](the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md), for the rapid decay of $\Lambda(f, s)$ in vertical strips
- [Functional equation of the $L$-function of a newform](../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for the continuation and functional equation of $\Lambda(f, s)$, whose sign $-\varepsilon$ there is $\varepsilon(f)$ here
- [Twists of weight-two newforms by quadratic characters](quadratic-twist-of-newform.md), for $f \otimes \chi$ and its sign (§2.2)
- [Coefficientwise bound for $L(f, s) L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/psi-coefficient-bound.md), for (C1) for $\Psi$
- [Coefficientwise bound for $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/g-coefficient-bound.md), for (C1) for $G$
- [Euler factors of $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/g-euler-factors.md), for (C2) and the factor $G_p$ at $p \mid d$
- [Completed product for Goldfeld's condition (C3) from a weight-two newform](newform-goldfeld-oesterle-conditions-proof/completed-product-condition-c3.md), for (C3)
- [Goldfeld's condition (C4) for $L(f, s) L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/condition-c4-for-newform.md), for (C4)
- [Bound for the Euler factor `G_p(1)` in Oesterlé's construction](../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-euler-factor-norm-div-ge.md), with $a = a_p(f)$, for the bounds on $|G_p(1)|/(1 + p^{-1})$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §4.1, Proposition 2 and the value of $G_p(1)$ (p. 319), §4.2 (p. 320) for the common-prime case not stated here, and §§2.1–2.3 (pp. 312–314) for the properties of newforms used, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, (7.1) (p. 231), for the functional equation $L^*(E, s) = \pm L^*(E, 2 - s)$, [https://doi.org/10.1007/BF01388809](https://doi.org/10.1007/BF01388809).
