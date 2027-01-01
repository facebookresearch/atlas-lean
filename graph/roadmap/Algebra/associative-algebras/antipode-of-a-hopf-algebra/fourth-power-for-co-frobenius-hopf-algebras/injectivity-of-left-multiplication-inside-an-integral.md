# Injectivity of left multiplication inside an integral

Let $H$ be a Hopf algebra over a field $k$, with coproduct
$\Delta(h)=\sum h_1\otimes h_2$, counit $\varepsilon$ and bijective antipode
$S$. Put $T=S^{-1}$. Let $\lambda:H\to k$ be a linear functional satisfying
$\sum h_1\lambda(h_2)=\lambda(h)1$ for every $h\in H$. Assume $\lambda\ne0$.
Then the linear map

$$
H\longrightarrow\operatorname{Hom}_k(H,k),\qquad
 a\longmapsto\bigl(x\longmapsto\lambda(a x)\bigr)
$$

is injective. Neither finite dimension of $H$ nor surjectivity onto the full
dual is assumed.

## Depends on

- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)

## Proof depends on

- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md): use the antipode identities and apply the counit to the second tensor factor.
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md): choose a basis of the span of the finitely many first factors.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): compare coefficients after applying the injective antipode.
- [Translating a left integral on both sides](translating-a-left-integral-on-both-sides.md): take $b=1$ to control the coproduct of an element of the kernel.
- [The antipode reverses products](../unipotence-from-commuting-degree-one-elements/antipode-reverses-products.md): the reverse antipode identity gives $\sum a_2 T(a_1)=\varepsilon(a)1$.
- [The antipode fixes the unit](../unipotence-from-commuting-degree-one-elements/antipode-fixes-unit.md): the inverse antipode fixes the unit.

## Expansion

Write the coproduct with linearly independent first factors. Show that the
second factors are in the kernel and that the counit vanishes there. Compare
this injectivity statement with the corresponding map in (1.7).

## Sources

For the application: M. Beattie, D. Bulacu and B. Torrecillas, *Radford’s
$S^4$ formula for co-Frobenius Hopf algebras*, arXiv:math/0511535v2,
§1.1, pp. 2–3, and Lemma 2.5, p. 5.
