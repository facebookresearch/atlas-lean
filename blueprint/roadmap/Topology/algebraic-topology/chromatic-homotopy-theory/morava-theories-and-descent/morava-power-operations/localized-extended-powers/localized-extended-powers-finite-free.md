# Localized extended powers preserve finite-free modules

For every finite-free $E$-module $M$ and every $m\ge0$, $LP_m(M)$ is finite free. Homogeneous basis degrees may be even or odd.

## Proof sketch

For $M=\Sigma^cE$ in weight $p$, the $C_p$-extended power is $E$ smashed
with the Thom spectrum of $c\rho_{C_p}$. It is finite free after completion,
so the Sylow retract supplies the result for $LP_p(\Sigma^cE)$. For
$0<i<p$, the trivial subgroup is Sylow in $\Sigma_i$; thus $LP_i$ on a
finite free module is a retract of its finite tensor power. The binomial
formula then proves the weight-$p$ result for every finite wedge of
shifts. For $r\ge1$, the $r$-fold wreath power of $\Sigma_p$ on $p^r$
letters gives the $r$-fold composite of $LP_p$, inserting or removing
intermediate completions by $LP_p\simeq LP_pL$.

Write $m=\sum_r a_r p^r$ with $0\le a_r<p$. The product of $a_r$ copies
of each iterated wreath group acting on disjoint $p^r$-blocks has index
prime to $p$ in $\Sigma_m$. Its localized extended power is the completed
smash of the corresponding finite-free factors. Their relative smash is
already finite free and complete. The Sylow retract gives the result for
$LP_m$; weight zero is $E$.

## Depends on

- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)
- [Finite-free module homotopy has a finite wedge realization](../module-completion-and-freeness/finite-free-module-wedge-realization.md)

## Proof depends on

- [Finite freeness of cyclic permutation Thom spectra](cyclic-permutation-thom-finite-freeness.md)
- [The Sylow-subgroup extended-power retract](sylow-extended-power-retract.md)
- [The finite-sum binomial formula for extended powers](extended-power-binomial-formula.md)
- [Wreath-product substitution of extended powers](extended-power-wreath-substitution.md)
- [Finite-free module duality and retract closure](../module-completion-and-freeness/finite-free-module-duality-and-retracts.md)
- [Localized extended powers and their monad](localized-extended-power-monad.md)
- [The prime-to-$p$ index of the base-$p$ wreath subgroup](base-p-wreath-subgroup-sylow-index.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.9, pp. 337–338 (arXiv v2 Proposition 3.17).
