# Kasparov stabilization of a countably generated Hilbert module

Let \(B\) be a possibly nonunital complex C-star algebra and let \(E\) be a
complete, countably generated right Hilbert \(B\)-module. Countable
generation means that a sequence \((\eta_n)\) has dense \(B\)-linear span.

The standard module \(H_B\) is the norm completion of finite-support
\(B\)-valued sequences, with
\[
 \langle(b_n),(c_n)\rangle=\sum_n b_n^*c_n,\qquad
 \|(b_n)\|=\left\|\sum_n b_n^*b_n\right\|^{1/2}.
\]
There is an adjointable unitary
\[
 E\oplus H_B \ \cong\ H_B.
\]
A unitary here is a bijective \(B\)-linear map preserving the coefficient
inner product, with its inverse equal to its adjoint. The assertion uses
the completed modules and their given norms.

It holds for arbitrary \(B\); sigma-unitality of \(B\) is not a
hypothesis. When \(B\) is not sigma-unital, \(H_B\) itself need not be a
countably generated \(B\)-module. The zero module and zero coefficient
algebra are included.

For explicitly graded \(B\) and \(E\), use
\(\widehat H_B=H_B\oplus H_B^{\mathrm{op}}\), with even and odd copies.
The graded form gives a degree-zero adjointable unitary
\(E\oplus\widehat H_B\cong\widehat H_B\). Equivalently, it realizes \(E\)
as the range of a degree-zero adjointable projection in the graded standard
module.

## Depends on

- [Norm-compatible right C-star modules](../norm-compatible-right-cstar-modules.md).
- [Completed standard module](../../../../not-yet-classified/standard/standard.md).
- [Countably indexed standard module](../../../../not-yet-classified/standard/h.md).
- [Adjointable endomorphisms](../../../../not-yet-classified/adjointable/end.md).
- [Unitary module equivalences](../../../../not-yet-classified/unitary/unitary-equiv.md).
- [Graded Hilbert-module and tensor inputs](graded-interior-tensor-product.md).

## Proof depends on

- [Finite-support standard module](../../../../not-yet-classified/standard/standard-pre.md).
- [Unitization inclusion](../../../../not-yet-classified/unitization/unitization-inclusion.md).
- [Module rank-one operators](../../../../not-yet-classified/compact/rank-one.md).
- [Right module factorization](../../../../not-yet-classified/factorization/exists-right-factor.md).

## Expansion

Construct the compact operator from a repeated bounded generating sequence
to \(E\oplus H_B\), prove its dense-range and positive-square dense-range
properties, then extend its polar isometry to a unitary. A general
Hilbert-module operator is not assumed to admit a polar decomposition.
The unitization reduction must return to the original \(B\)-modules.
The graded projection realization is a separate characteristic result.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.
- Nigel Higson and John Roe, *Analytic K-Homology*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../../sources/functional-analysis-operator-k-foundations.md#stabilization-scope).
