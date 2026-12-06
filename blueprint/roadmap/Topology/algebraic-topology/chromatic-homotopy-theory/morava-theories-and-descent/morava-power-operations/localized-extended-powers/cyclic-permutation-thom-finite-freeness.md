# Finite freeness of cyclic permutation Thom spectra

Let $\rho_{C_p}$ be the real regular $p$-dimensional representation. For every $c\in\mathbb Z$, the completed homology $E_*^\wedge(BC_p^{c\rho_{C_p}})$ is a finite-free graded $E_*$-module.

## Proof sketch

For $c=0$, finite-free cochains give finite-free completed homology by
$K(n)$-local duality. The real representation $2d\rho_{C_p}$ underlies
the virtual complex representation $d(\rho_{C_p}\otimes_{\mathbb R}\mathbb C)$,
so the complex Thom isomorphism reduces even $c$ to $0$ and odd $c$ to
$1$, with degree shifts. For odd $p$, the reduced real regular representation
admits a complex structure; the remaining trivial real line contributes a
suspension. For $p=2$, the sign-line sphere bundle is contractible and
its Thom space is based $BC_2$. The extra trivial real line gives the
suspension of its reduced suspension spectrum, a retract of
$\Sigma\Sigma^\infty_+BC_2$. Completed $E$-homology preserves the retract.

## Depends on

- [Completed Morava E-homology](../../continuous-morava-descent/completed-morava-e-homology.md)
- [Finite-free module duality and retract closure](../module-completion-and-freeness/finite-free-module-duality-and-retracts.md)

## Proof depends on

- [Cyclic Morava E-cochains are finite free](morava-e-cyclic-cochains-finite-free.md)
- [Finite-free cochains and completed homology](finite-free-cochains-completed-homology-duality.md)
- [Thom isomorphism for complex bundles](../../../../complex-oriented-cohomology/thom-isomorphism.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Lemma 3.11, pp. 337–338 (arXiv v2 Lemma 3.19).
- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, §8, especially Theorem 8.6, pp. 47–48, for dualizability from finitely generated cohomology.
