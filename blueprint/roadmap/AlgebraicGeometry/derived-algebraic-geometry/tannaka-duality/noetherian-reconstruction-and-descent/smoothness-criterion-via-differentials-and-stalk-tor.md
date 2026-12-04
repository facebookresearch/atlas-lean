# Smoothness is detected by differentials, fibres and the stated Tor vanishing

For an almost finitely presented morphism f:X→Y of classical schemes, suppose Omega^1_(X/Y) is locally free, every fibre of f is smooth, and Tor_1^(O_(Y,f(x)))(O_(X,x),kappa(f(x)))=0 for every x. Then f is smooth.

## Proof sketch

Work at an affine presentation R→P→B with P polynomial and kernel I. The conormal sequence has locally free quotient Ω_B/R, so its kernel K is a direct summand and I/I²=K⊕K_prime. Tor1(B,κ(p))=0 identifies I after fibre base change with the fibre presentation ideal. On each smooth fibre the conormal map is injective, so K_prime has zero residue fibres. Finite generation and the existing Nakayama lemma give K_prime=0. The polynomial-presentation comparison then identifies the naive cotangent with a finite locally free module in degree0; the existing smooth-algebra criterion proves smoothness.

## Depends on

- [Smooth morphisms of schemes](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Module of Kähler differentials](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)
- [Smooth algebra](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/smooth-algebra.md)
- [Tor modules of ordinary modules](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/classical-tor-module.md)

## Proof depends on

- [Tor1 detects the kernel after tensoring a flat presentation](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/tor-one-base-change-kernel.md)
- [The conormal differential exact sequence](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/conormal-differential-exact-sequence.md)
- [Polynomial presentations compute the same naive cotangent model](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/naive-cotangent-polynomial-presentation-comparison.md)
- [Nakayama's lemma for finitely generated submodules](../../../../RingTheory/local-rings/nakayama-lemma.md)
- [Smooth algebra](../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/smooth-algebra.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv1507.01925v1 — [source edition](https://arxiv.org/pdf/1507.01925v1), Lemma5.11, complete conormal proof, and Remark5.12 counterexample without Tor.

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv1507.01925v1 — [checked edition](https://arxiv.org/pdf/1507.01925v1), Lemma5.11, complete conormal proof, and Remark5.12 counterexample without Tor.
