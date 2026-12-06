# K-local completion of a free module computes ordinary coefficient completion

If the graded homotopy of an $E$-module $F$ is free on a homogeneous basis
of any cardinality, then there is a natural isomorphism
$\pi_*LF\cong(\pi_*F)^\wedge_{\mathfrak m}$ identifying the localization map
on homotopy with ordinary completion.

## Proof sketch

A choice of homogeneous basis realizes $F$ by a wedge of suspended
copies of $E$. Use the tower of generalized Moore spectra $S/I_a$ in
$K(n)$-localization. The natural quotient map identifies
$\pi_*(F\wedge S/I_a)$ with $(\pi_*F)/I_a(\pi_*F)$: the identification
for the unit $E$ passes to arbitrary wedges and shifts. The tower of
quotients is surjective, so its $\varprojlim^1$ term vanishes. The ideals
$I_a$ are cofinal with the powers of $\mathfrak m$, giving the formula
and its naturality in maps of homotopy-free modules.

## Depends on

- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [Two-periodic homotopy modules of Morava E](../e-modules-and-completion/two-periodic-homotopy-modules.md)

## Proof depends on

- [K-localization on E(n)-local spectra](finite-type-localization-of-e-n-local-spectra.md)
- [Underlying spectra of module localization](morava-module-localization-underlying-spectrum.md)
- [Milnor exact sequence of a tower](../../../../stable-homotopy-theory/milnor-exact-sequence-of-a-tower.md)

## Sources

- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, Propositions 4.22, 7.10(e), and 8.4(c), pp. 30–32, 44–46.
- M. Hovey, [*Some spectral sequences in Morava E-theory*](https://drewkh.folk.ntnu.no/hovey_ss.pdf), author manuscript dated March 1, 2004, Corollary 2.4, p. 12, for the free-module case and its comparison map.
