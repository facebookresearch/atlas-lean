# The completed free degree-zero algebra has p-torsion-free coefficients

For the $K(n)$-localized free commutative $E$-algebra on one degree-zero free generator, $\pi_0LP(E)$ is $p$-torsion free. More precisely, it is the maximal-ideal completion of $\bigoplus_{m\ge0}\pi_0LP_m(E)$, a direct sum of finite free $E_0$-modules.

## Proof sketch

The weight coefficients are finite free and even, so their direct sum is
free over $E_0$. The comparison on flat input identifies $\pi_0LP(E)$
with the ordinary completion of that sum. Choose a free basis indexed by
$I$; the completion is the submodule of $\prod_I E_0$ of families whose
coordinates tend to zero $\mathfrak m$-adically. Indeed, a compatible
family in the inverse system of direct sums modulo $\mathfrak m^a$
is exactly such a family, by completeness of $E_0$. Multiplication by
$p$ is injective on the product because it is injective on $E_0$.

## Depends on

- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)
- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [The unital free E-algebra power functor](unital-free-e-algebra-power-functor.md)

## Proof depends on

- [Localized extended powers preserve finite-free modules](localized-extended-powers-finite-free.md)
- [Completed algebraic power operations on flat modules](../morava-e-power-operation-flat-completion.md)
- [Lubin–Tate deformation representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [Even parity of localized extended powers on even finite-free input](even-input-extended-power-parity.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.9, Remark 3.12, and Proposition 4.9, pp. 337–338, 346–347.
- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, §2, especially Proposition 2.3, for pro-free coefficient modules and their regular sequence.
