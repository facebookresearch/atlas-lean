# Smoothness is detected by differentials, fibres and the stated Tor vanishing

For an almost finitely presented morphism f:X→Y of classical schemes, suppose
Omega^1_(X/Y) is locally free, every fibre of f is smooth, and
Tor_1^(O_(Y,f(x)))(O_(X,x),kappa(f(x)))=0 for every x. Then f is smooth.

## Proof sketch

Factor the affine ring map through a smooth polynomial algebra. The Tor condition makes
its ideal and conormal presentation commute with fibres; local freeness splits the
conormal map. Smooth fibres and Nakayama kill the residual kernel, so the naive
cotangent complex is a finite projective module in degree zero, which gives smoothness.

## Depends on

- [Smooth morphisms of schemes](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)

## Expansion

- The source uses the classical Kähler-differential sheaf, stalk/Tor constructions, Nakayama, and the finite-presentation naive-cotangent smoothness criterion (Stacks00S0/00T2). Reuse their canonical commutative-algebra/scheme pages in the manifest.

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv 1507.01925v1 — [checked edition](https://arxiv.org/pdf/1507.01925v1), Lemma 5.11, complete conormal proof, and Remark 5.12 counterexample without Tor.
