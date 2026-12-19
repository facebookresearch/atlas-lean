# Unpacking and repacking extension slots for digit extraction

Let $p$ be prime, $a\ge1$ an integer and $m$ a positive integer coprime to
$p$. Put $A=\mathbb Z/p^a\mathbb Z$, $d=\operatorname{ord}_m(p)$ and
$R=A[X]/(\Phi_m)$ for the $m$th cyclotomic polynomial $\Phi_m$. Let
$E=A[X]/(F)$ for a monic factor $F$ of $\Phi_m$ lifting an irreducible
factor modulo $p$, and put $\zeta=X\bmod F$. Take one representative $h$
per coset of $\langle p\rangle$ in $(\mathbb Z/m\mathbb Z)^\times$.
Slot $h$ of a plaintext $\beta\in R$ is $\beta(\zeta^h)\in E$.

Write $\sigma:R\to R$ for substitution of $X^p$ for $X$. For each
$0\le i<d$, let $\beta^{(i)}\in R$ have as its slot $h$ the coefficient
$a_{h,i}\in A$ in

$$
\beta(\zeta^h)=\sum_{i=0}^{d-1}a_{h,i}\zeta^i.
$$

There are constants $\kappa_{i,f}\in R$ for $0\le i,f<d$, independent of
$\beta$, that unpack every plaintext as

$$
\beta^{(i)}=\sum_{f=0}^{d-1}\kappa_{i,f}\sigma^f(\beta)
\qquad(0\le i<d),
$$

where the zeroth iterate is the identity. With $Z\in R$ having value
$\zeta$ in every slot, the repacking formula is

$$
\beta=\sum_{i=0}^{d-1}Z^i\beta^{(i)}.
$$

## Depends on

- [Plaintext Ring](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-ring.md)
- [Plaintext Slots](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-slots.md)
- [Multiplicative order modulo $n$](../../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/primitive-roots-modulo-prime-powers/mul-ord-mod.md)
- [Cyclotomic Substitution](../../../privacy-preserving-machine-learning/encrypted-inference/cyclotomic-substitution.md)

## Proof depends on

- [Slot Factor nat Degree](../../../privacy-preserving-machine-learning/encrypted-inference/slot-factor-nat-degree.md)
- [Frobenius expansion of a linear map on a plaintext slot](slot-frobenius-expansion.md)
- [Plaintext CRT](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-crt.md)

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §2.2, Equation (1), p. 4; §2.4, pp. 5–6; §4.3, pp. 12–13, power basis unpacking and repacking.
