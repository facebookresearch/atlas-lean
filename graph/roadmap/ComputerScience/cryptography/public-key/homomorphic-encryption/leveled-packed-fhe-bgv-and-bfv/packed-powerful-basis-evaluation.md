# Evaluation and its inverse on packed powerful basis coefficients

Let $m=\prod_{i=1}^t m_i$ for $t\ge1$ pairwise coprime positive factors, and
let $p$ be a prime not dividing $m$. For an integer $a\ge1$ put
$A=\mathbb Z/p^a\mathbb Z$ and $R=A[X]/(\Phi_m)$, where $\Phi_m$ is the
$m$th cyclotomic polynomial. Write $U_b=(\mathbb Z/b\mathbb Z)^\times$,
$\varphi(b)=|U_b|$ and $d=\operatorname{ord}_m(p)$.

Assume $\operatorname{ord}_{m_1}(p)=d$. Assume also that
$U_{m_1}/\langle p\rangle$ and each $U_{m_i}$ for $i>1$ are cyclic.
Choose units $g_i$ modulo $m_i$ representing generators of these respective
groups. Their group sizes are $k_1=\varphi(m_1)/d$ and $k_i=\varphi(m_i)$
for $i>1$. Index the slots by tuples $b=(b_1,\ldots,b_t)$ with $0\le b_i<k_i$.
Let $h_b$ be the residue modulo $m$ given by $h_b\equiv g_i^{b_i}\pmod{m_i}$
for every $i$.

Take $E=A[X]/(F)$ for a monic factor $F$ of $\Phi_m$ lifting an irreducible
factor modulo $p$, and let $\zeta$ be the class of $X$ in $E$. Slot $b$ of
$\alpha\in R$ reads $\alpha(\zeta^{h_b})$. Write $\alpha=\operatorname{PowToPoly}(f)$,
where the degree of $f$ in each $X_i$ is less than $\varphi(m_i)$. Pack the
coefficients of $f$ into the slots of $\beta\in R$ as follows. For fixed
exponents $j_2,\ldots,j_t$ of $X_2,\ldots,X_t$, put the corresponding
$\varphi(m_1)$ coefficients in the slots $(b_1,j_2,\ldots,j_t)$, using a
fixed ordering and storing $d$ coefficients per slot in the basis
$1,\zeta,\ldots,\zeta^{d-1}$.

The following $t$ stages send $\beta$ to $\alpha$. In stage $i$, hold the
other indices fixed and replace the coefficient vector in direction $i$
by the values of its polynomial at

$$
\xi_{i,b_i}=(\zeta^{m/m_i})^{g_i^{b_i}},\qquad 0\le b_i<k_i.
$$

The first stage is $A$-linear on the $k_1d$ base coefficients of each
such vector; later stages are $E$-linear on $k_i$ entries. At the end,
slot $b$ holds $f(\xi_{1,b_1},\ldots,\xi_{t,b_t})=\alpha(\zeta^{h_b})$.
Each stage is invertible, and applying the inverse stages in order
$t,\ldots,1$ recovers $\beta$ from $\alpha$ over the same $A$.

## Depends on

- [The powerful basis isomorphism for a cyclotomic plaintext ring](powerful-basis-isomorphism.md)
- [Multiplicative order modulo $n$](../../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/primitive-roots-modulo-prime-powers/mul-ord-mod.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Plaintext Slots](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-slots.md)

## Proof depends on

- [Slot representatives from a coprime factorization](slot-representatives-from-coprime-factors.md)
- [Slot Factor nat Degree](../../../privacy-preserving-machine-learning/encrypted-inference/slot-factor-nat-degree.md)
- [Plaintext CRT](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-crt.md)

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §2.2, Equation (1), p. 4; §§4.1–4.2.2, pp. 8–12, in particular restrictions I and II on p. 10 and the reverse stages on p. 12; §4.3, p. 12, for the slot basis.
