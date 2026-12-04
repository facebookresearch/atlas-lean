# Perfect modules embed in the pullback lax category

For a pullback square of E_1 rings A->B, A->A_prime, B->B_prime and A_prime->B_prime, scalar extension Perf(A)->Perf(A_prime) lax-times_(Perf(B_prime)) Perf(B) is fully faithful.

## Proof sketch

On module categories its right adjoint sends (M,N,f) to the A-module pullback M times_(N tensor_B B_prime) N. The unit on A is the given ring pullback. Both sides preserve colimits and stable finite limits, so the unit is an equivalence on all A-modules; restrict to perfect objects.

## Depends on

- [Lax pullbacks of stable categories](stable-lax-pullback-category.md)
- [Algebraic K-theory of an associative ring spectrum](../stable-categorical-k-theory/categorical-k-invariants/k-theory-of-ring-spectra.md)
- [Module spectra over a ring spectrum](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)

## Sources

- M.Land and G.Tamme, On the K-theory of pullbacks, Annals of Mathematics190 (2019),877--930 — [source edition](https://doi.org/10.4007/annals.2019.190.3.4), Lemmas1.6--1.7 and their complete right-adjoint/unit proof, pp7--8.
