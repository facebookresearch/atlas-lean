# Localized extended powers preserve finite-free modules

For every finite-free $E$-module $M$ and every $m\ge0$, $LP_m(M)$ is finite free. Homogeneous basis degrees may be even or odd.

## Proof sketch

For a single shift of E and m=p, identify the cyclic extended power with the permutation Thom spectrum and use its finite freeness; the Sylow retract gives the symmetric p-power. The binomial formula and the prime-to-p retract at weights below p extend this to finite sums of shifts. Iterate the wreath-product identity for p-power weights. Write m in base p, and use the product of iterated p-wreath groups on its blocks, which contains a Sylow subgroup of Σ_m. Its extended power is a finite tensor product of the already finite-free pieces, and the Sylow retract finishes. Weight0 is E.

The base-p block-subgroup theorem explicitly computes the wreath group orders and their Sylow index. This closes the local order-calculation step, with Sigma_m as the ambient group. The cyclic Thom, parity, binomial and wreath-substitution inputs remain as in the original proof.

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
- [The base-p wreath subgroup has prime-to-p index](../permutation-theory-support/base-p-wreath-subgroup-sylow-index.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.9 and its full induction, pp. 337–338 (arXiv v2 Proposition3.17)..
