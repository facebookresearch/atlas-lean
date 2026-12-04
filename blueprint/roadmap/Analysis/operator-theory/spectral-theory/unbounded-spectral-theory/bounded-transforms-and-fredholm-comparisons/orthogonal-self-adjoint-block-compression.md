# Orthogonal block compression preserves the literal self-adjoint domain

Let D be densely defined self-adjoint on a complex Hilbert space H and let P=P*=P² be bounded, with PDom(D)⊆Dom(D) and a bounded extension C of [D,P]. Set Q=I−P and

$$V=(2P-I)C=PC-CP, D_b=D+V=PDP+QDQ$$

on exactly Dom(D). Then V is bounded self-adjoint and D_b is self-adjoint on this domain. The restriction $D_P:PH\supset P\operatorname{Dom}(D)\to PH$, $D_Px=PDx$, is self-adjoint. If D has compact resolvent, so do D_b and D_P. If Γ is a bounded self-adjoint involution preserving Dom(D), DΓ=−ΓD there and PΓ=ΓP, both compressed blocks are odd for the induced grading.

## Proof sketch

On the dense original domain, C*=−C and PC+CP=C. Hence (2P−I)C is self-adjoint and equals the negative off-diagonal part of D. Kato–Rellich gives the original self-adjoint domain, and P commutes with D_b there. The nonreal resolvents restrict onto PH with range PDomD; the two-range criterion gives self-adjointness of the restriction. The second resolvent identity preserves compactness for D_b, and the restricted resolvent is a bounded compression of that compact resolvent. The grading relations are preserved because P is even and the correction is odd.

## Depends on

- [Nonreal resolvents of a self-adjoint operator](../self-adjoint-nonreal-resolvent.md)
- [Kato–Rellich self-adjointness](../self-adjoint-perturbation/kato-rellich-self-adjointness.md)

## Proof depends on

- [Compact-resolvent bounded transforms differ compactly under bounded perturbation](compact-resolvent-bounded-transform-perturbation.md)
- [The two-range self-adjointness criterion](../symmetric-two-resolvent-criterion.md)
- [The second resolvent identity for an operator sum](../self-adjoint-perturbation/self-adjoint-second-resolvent-identity.md)

## Sources

- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Section3, author p.11, exact path D+t(2P−I)[D,P] to PDP+(I−P)D(I−P).
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem6.4 and Lemma6.5, p.135; two-range self-adjoint criterion, Lemma2.3, pp.63–64.
