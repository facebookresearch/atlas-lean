# Connections on a graded interior tensor product

Let \(D,B\) be graded, possibly nonunital complex C-star algebras. Let
\(E_1\) be a complete, countably generated graded right Hilbert \(D\)-module,
let \(E_2\) be a complete graded right Hilbert \(B\)-module, and let
\(\psi:D\to\mathcal L_B(E_2)\) be a graded nonunital star representation.

Suppose \(F_2\in\mathcal L_B(E_2)\) is homogeneous of degree \(q\) and
\([F_2,\psi(d)]_{\mathrm{gr}}\in\mathcal K_B(E_2)\) for every homogeneous
\(d\in D\). Put \(E=E_1\widehat\otimes_\psi E_2\).
For homogeneous \(\xi\in E_1\), let
\(T_\xi:E_2\to E\) be the actual creation operator
\(T_\xi\eta=\xi\otimes\eta\).

An \(F_2\)-connection is an adjointable operator \(F\in\mathcal L_B(E)\)
such that, for homogeneous \(\xi\) of degree \(p\),
\[
 T_\xi F_2-(-1)^{pq}F T_\xi\in\mathcal K_B(E_2,E),\qquad
 F_2T_\xi^*-(-1)^{pq}T_\xi^*F\in\mathcal K_B(E,E_2).
\]
Both expressions, with their stated domains and codomains, are required.

Such a connection exists and can be chosen homogeneous of degree \(q\).
If \(F_2\) is self-adjoint, \(F\) can be chosen self-adjoint.
More generally, a norm-continuous path \(t\mapsto F_2^t\) for
\(t\in[0,1]\), all with
compact graded coefficient commutators, admits a norm-continuous path
of connections \(t\mapsto F^t\). Constant degree and self-adjointness can
be preserved along the path.

After extending the coefficient action to the forced unitization
\(D^+\), identify the standard interior tensor product with
\(\widehat H\widehat\otimes_{\mathbb C}E_2\), where \(\widehat H\)
is the graded scalar sequence Hilbert space. On this scalar tensor product
the Grassmann operator has the literal value
\[
 G(x\otimes\eta)=(-1)^{q|x|}x\otimes F_2\eta.
\]
The projection realization of \(E_1\) in the standard \(D^+\)-module
gives the compression \((P\widehat\otimes1)G(P\widehat\otimes1)\).
The compact commutator hypothesis proves the two connection equations
after returning to the original \(D\)-module tensor product.

No unit or sigma-unitality assumption is added to \(D\) or \(B\), and the
coefficient representation may be degenerate. The resulting operators
must act on the constructed tensor product with its original norm.

## Depends on

- [Graded interior tensor product and creation operators](graded-interior-tensor-product.md).
- [Kasparov stabilization](kasparov-stabilization.md).
- [Adjointable module endomorphisms](../../../../not-yet-classified/adjointable/end.md).
- [Compact module endomorphisms](../../../../not-yet-classified/compact/compact-end.md).

## Proof depends on

- [Explicit C-star grading](../../../../not-yet-classified/grading/cstar-grading.md).
- [Unitization inclusion](../../../../not-yet-classified/unitization/unitization-inclusion.md).

## Expansion

Construct the graded Grassmann operator on the standard tensor product,
then its compression on a complemented module. Prove the compactness of
both creation-operator errors and the parameter-continuity law. This is a
connection theorem; existence of the Kasparov product additionally needs
its positivity condition and the Technical Theorem.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.
- Nigel Higson and John Roe, *Analytic K-Homology*.
