# The circle models intrinsic suspension and loops

In the localization of the complete pointed simplicial HSS model, derived circle tensor X∧S^1 is the intrinsic suspension 0⊔_X0, and its derived cotensor is the intrinsic loop object 0×_X0. These comparisons identify the original derived tensor/cotensor adjunction, including its unit and counit, with the intrinsic suspension–loop adjunction.

## Proof sketch

Write $QX$ and $RY$ for a cofibrant source and fibrant target. Their
simplicial mapping complex $K$ is Kan and pointed by the zero map.
By the pointed simplicial tensor adjunction, the mapping complex out
of $QX\wedge S^1$ into $RY$ is $\operatorname{Map}_*(S^1,K)$.
The map from paths in $K$ to the two endpoints is a Kan fibration,
and the subspace with both endpoints the basepoint represents the
homotopy pullback $*\times^h_K *$. Via the derived mapping-space
comparison, this is precisely the space of maps from the pushout
$0\sqcup_X 0$ to $Y$. These comparisons are natural in both
variables and use the two endpoints of the pointed simplicial cylinder.

The free product formula, extended by the defining coequalizer of
the smash over the sphere, identifies tensor with the pointed circle
with smash by $F_0S^1$. The natural mapping-space comparison identifies
that derived left adjoint with intrinsic suspension. Taking its right
adjoint by the same representing equivalence identifies the derived
cotensor with the intrinsic loop pullback and transports the actual
unit and counit as mates. No comparison with another spectrum model
is used.

## Depends on

- [The category of spectra](../../spectra.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [Pointed simplicial sets](../../../../not-yet-classified/basic/pointed-sset.md)
- [The smash–function-spectrum adjunction](../smash-function-adjunction.md)

## Expansion

Construct the natural pointed cylinder/path mapping comparison and its mates.

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Definition 6.1.1 and Lemma 6.1.2, pointed cylinder/cotensor descriptions.
- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Definition 2.2.5 and Proposition 2.2.6; Theorem 3.1.14.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Definition 7.10.7 and Proposition 7.10.13 for the derived mapping-space comparison.
