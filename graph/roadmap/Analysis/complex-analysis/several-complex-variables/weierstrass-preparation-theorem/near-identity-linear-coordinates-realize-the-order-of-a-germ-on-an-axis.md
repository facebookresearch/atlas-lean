# Near-identity linear coordinates realize the order of a germ on an axis

Let $f$ be a nonzero holomorphic germ at $0\in\mathbb C^n$, with $f(0)=0$. Let $d$ be the least total degree of a nonzero homogeneous term of its Taylor series. If $t\mapsto f(t,0,\ldots,0)$ is not the zero germ, its order is at least $d$; the inequality can be strict.

For every neighborhood of the identity matrix there is an invertible complex matrix $L$ in that neighborhood such that the one-variable germ $t\mapsto (f\circ L)(t,0,\ldots,0)$ has order exactly $d$. This choice is possible even when the original axis restriction vanishes identically.

The statement distinguishes the first coordinate, while the source, the example and the dependency notes below distinguish the last, an equivalent convention after permuting coordinates.

For example, $f(z,w)=z^2+w^3$ has total order two but has order three on the $w$-axis. Replacing $z$ by $z+\varepsilon w$ gives order two on that axis for arbitrarily small nonzero $\varepsilon$.

## Depends on

- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): only values near the origin matter; nonzero means the function is not identically zero on any neighborhood there.
- [Taylor Homogeneous Part](../rings-of-convergent-power-series/taylor-homogeneous-part.md): group the convergent Taylor series by total degree to define its first nonzero homogeneous term.
- [Comap Equiv](../rings-of-convergent-power-series/comap-equiv.md): a linear change of coordinates acts by precomposition.
- [Is Regular In Z1](../weierstrass-division-theorem/is-regular-in-z1.md): regularity in the distinguished variable tests the first nonzero coefficient after all other coordinates are set to zero; the coordinate called first in the linked definition is called last here.

## Proof depends on

- [Eventually has Sum taylor Coeff](../rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): if $H_j$ is the homogeneous part of degree $j$, then the coefficient of $t^j$ in $f(tv)$ is $H_j(v)$. Thus every direction loses the terms below degree $d$, and a direction retaining $H_d$ gives order $d$.
- [The complement of the zero set is dense](../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): the nonzero polynomial $H_d$ takes nonzero values at vectors $v$ arbitrarily near the last standard basis vector. Replace the last column of the identity by $v$; the resulting matrix tends to the identity and has determinant $v_n$, which is nonzero for $v$ sufficiently close.

## Related topics

- [Regularity after a linear change of coordinates](../rings-of-convergent-power-series/exists-is-regular-in-z1-comap-equiv.md): the unrestricted linear-change result gives the right axis order but does not specify how near the change may be to the identity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=174), v4.5 (December 9, 2026), §6.2, printed p. 174: the paragraph before Exercise 6.2.5 discusses an arbitrarily small coordinate change when the axis slice vanishes; the paragraph after Exercise 6.2.8 compares the two orders and gives the two-variable shear example. Exercise 6.2.5 asks for proof of the preceding existence assertion. For total order and the slice hypothesis see [Definition 6.2.1 and Theorem 6.2.3, pp. 169–170](https://www.jirka.org/scv/scv.pdf#page=169). The leading-term argument here is an independent verification.
