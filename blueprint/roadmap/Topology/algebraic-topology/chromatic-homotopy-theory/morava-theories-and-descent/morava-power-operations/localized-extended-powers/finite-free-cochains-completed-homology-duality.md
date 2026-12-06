# Finite-free cochains and completed homology

Let $X$ be any spectrum. Its $E$-valued function module $F(X,E)$ is
finite free if and only if the completed $E$-module $L(E\wedge X)$ is
finite free. In that case the two are $E$-duals of each other.

## Proof sketch

One may replace $X$ by its $K(n)$-localization: maps into $E$ and
completed $E$-homology do not change. If either coefficient module is
finite free, the corresponding finite-generation criterion gives
$K(n)$-local dualizability of $X$. The symmetric monoidal functor
$X\mapsto L(E\wedge X)$ from $K(n)$-local spectra to complete $E$-modules
sends its dual to the $E$-dual of $L(E\wedge X)$. This function module
is $F(X,E)$ by adjunction and is already local. Duals of finite free
$E$-modules reverse the basis shifts and stay finite free. The
biduality for the dualizable object gives the converse.

## Depends on

- [Completed Morava E-homology](../../continuous-morava-descent/completed-morava-e-homology.md)
- [Finite free Morava E-modules](../e-modules-and-completion/finite-free-morava-e-module.md)

## Proof depends on

- [Finite-free module duality and retract closure](../module-completion-and-freeness/finite-free-module-duality-and-retracts.md)
- [Function E-modules into complete targets are complete](../module-completion-and-freeness/function-module-into-complete-module.md)
- [K-local duality and coefficient finiteness](k-local-duality-and-coefficient-finiteness.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.5 (the specialization to a spectrum $X$), p. 335 (arXiv v2 Proposition 3.11).
- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, Theorem 8.6, pp. 47–48, for the finite-generation criterion and duality in the $K(n)$-local category.
