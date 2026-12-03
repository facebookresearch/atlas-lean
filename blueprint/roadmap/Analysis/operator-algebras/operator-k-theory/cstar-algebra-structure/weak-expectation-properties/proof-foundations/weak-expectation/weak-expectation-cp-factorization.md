# Positive weak expectations from a contractive factorization

A complex C*-algebra A has WEP under the fixed complete-contraction definition if and only if it has a faithful nondegenerate representation pi:A→B(K) and a UCP map Psi:B(K)→A** with Psi(pi(a))=a for a∈A. The zero algebra uses K=0.

## Proof sketch

Factor the first complete contraction alpha:A→B(H) by Haagerup–Paulsen as V*pi(a)W and restrict pi to its essential subspace. It is faithful because the original two-map composition is the canonical bidual inclusion. The map beta′(X)=beta(V*XW) is a complete contraction B(K)→A** extending pi(a)↦a. For a normal state omega on A**, f=omega beta′ has norm≤1 and f(pi(e_i))→1 along a positive contractive approximate unit of A. For each phase z, ||pi(e_i)+z(1−pi(e_i))||≤1, so |f(1−pi(e_i))|≤1−f(pi(e_i))→0. Hence f(1)=1 for every normal state, which gives beta′(1)=1. The unital complete-contraction criterion makes beta′ UCP. Conversely a star representation and a UCP map are completely contractive and give the prescribed factorization.

## Depends on

- [The weak expectation property](../../weak-expectation-property.md)
- [The enveloping C*-structure on the Banach bidual](../../../representations-and-biduals/cstar-bidual.md)

## Proof depends on

- [Factorization of completely bounded maps into B(H)](../../../../../similarity-and-representation-problems/operator-spaces-and-von-neumann-algebras/operator-spaces/duals-and-tensor-products/haagerup-paulsen-factorization.md)
- [Unital complete contractions are completely positive](../../../representations-and-biduals/proof-foundations/representations-and-norms/unital-complete-contraction-positive.md)
- [Positive contractive approximate-unit filter](../../../../../../not-yet-classified/canonical-approximate-unit/canonical-approximate-unit.md)

## Sources

- Gilles Pisier and Dimitri Shlyakhtenko, Grothendieck’s theorem for operator spaces, Inventiones Mathematicae 150 (2002), 185–217, DOI 10.1007/s00222-002-0235-x; arXiv:math/0108205v2 — [source edition](https://arxiv.org/pdf/math/0108205v2), §1.8 complete-contraction WEP convention.
- Narutaka Ozawa, About the QWEP conjecture, International Journal of Mathematics15(2004),501–530, DOI10.1142/S0129167X04002417; arXiv:math/0306067v2 — [source edition](https://arxiv.org/pdf/math/0306067v2), Definition3.1 positive weak-expectation convention, author p.7.
- Gilles Pisier, A simple proof of a theorem of Kirchberg and related results on C*-norms, Journal of Operator Theory35(1996),317–335; arXiv:math/9512205v1 — [source edition](https://arxiv.org/pdf/math/9512205v1), Lemma15 positive factorization convention.
