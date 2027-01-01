# Translating a left integral on both sides

Let $H$ be a Hopf algebra over a field $k$, with coproduct
$\Delta(h)=\sum h_1\otimes h_2$, counit $\varepsilon$ and bijective antipode
$S$. Put $T=S^{-1}$. Let $\lambda:H\to k$ be a linear functional satisfying
$\sum h_1\lambda(h_2)=\lambda(h)1$ for every $h\in H$. For $a,b,x\in H$,

$$
\sum x_1\lambda(a x_2 b)=
\sum S(a_1) T(b_1)\lambda(a_2 x b_2).
$$

No commutation of the two factors on the right is assumed.

## Depends on

- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)

## Proof depends on

- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md): apply the left integral identity to $a_2 x b_2$ and use coassociativity.
- [The antipode reverses products](../unipotence-from-commuting-degree-one-elements/antipode-reverses-products.md): reversing a product with $T$ gives the cancellation $\sum b_2 T(b_1)=\varepsilon(b)1$.
- [The antipode fixes the unit](../unipotence-from-commuting-degree-one-elements/antipode-fixes-unit.md): $T$ fixes $1$.

## Expansion

Check the translation conventions against the two dual actions in (1.3).
Keep left multiplication by $S(a_1)$ separate from right multiplication by
$T(b_1)$ when applying the integral identity.

## Sources

For the application: M. Beattie, D. Bulacu and B. Torrecillas, *Radford’s
$S^4$ formula for co-Frobenius Hopf algebras*, arXiv:math/0511535v2,
§1.1, pp. 2–3, and Lemma 2.5, p. 5.
