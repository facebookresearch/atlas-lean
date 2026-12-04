# First p-typical coefficient modulo the lower height ideal

Fix p and let A be any commutative \(\mathbb Z_{(p)}\)-algebra. Let G be a p-typical law obtained from the integral universal ring V. Write \(b_i\) for the images of the Hazewinkel generators and put \(J_i=(p,b_1,\ldots,b_{i-1})\) for i≥1. In \((A/J_i)[[x]]\), every coefficient of \([p]_G\) below degree \(p^i\) is zero, and the coefficient in degree \(p^i\) is the image of \(b_i\).

## Proof sketch

Use the universal integral Araki formula \([p]_G=\sum_{j\ge0}^{G}a_jx^{p^j}\), with a_0=p. The universal congruence \(a_j\equiv v_j\pmod p\) remains true under every specialization, including p-torsion coefficient rings. Modulo J_i, all summands with j<i vanish. The next summand has degree p^i and coefficient b_i; every subsequent summand has higher order. Formal addition has linear part x+y, so it preserves that first coefficient and creates no lower terms. This argument is in the integral coefficient ring and its quotients, never in A⊗Q.

## Depends on

- [p typical formal groups](../../../../../complex-oriented-cohomology/p-typical-formal-groups.md)
- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)

## Proof depends on

- [araki p series coefficients](../../../../../complex-oriented-cohomology/formal-groups-and-orientations/p-typical-formal-groups/araki-p-series-coefficients.md)
- [hazewinkel logarithm recursion](../../../../../complex-oriented-cohomology/formal-groups-and-orientations/p-typical-formal-groups/hazewinkel-logarithm-recursion.md)

## Sources

- D. C. Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, 2nd ed., AMS Chelsea, 2004. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Equations A2.2.1–2, Theorem A2.2.3 (integrality and congruence modulo p), and equation A2.2.4, printed pp. 353–355.
