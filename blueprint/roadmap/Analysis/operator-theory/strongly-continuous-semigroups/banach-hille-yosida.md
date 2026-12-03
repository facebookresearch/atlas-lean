# The Banach-space Hille–Yosida criterion

A linear operator A on a real or complex Banach space generates a C0 semigroup
satisfying ||T(t)||≤M exp(omega*t), with prescribed M≥1 and real omega, if and only if A
is closed and densely defined, every real lambda>omega belongs to its resolvent, and
||(lambda I−A)^(-m)||≤M/(lambda−omega)^m for all integers m≥1.

## Proof sketch

Necessity follows from closed/dense generators and the Laplace power formula. For
sufficiency shift omega to 0 and set A_lambda=lambda²R_lambda−lambda I. The
resolvent-power bounds give ||exp(tA_lambda)||≤M by its exponential series, and lambda
R_lambda→I strongly gives A_lambda x→Ax on D(A). These bounded approximants commute, so
the published commuting-limit lemma produces a semigroup with generator extending A.
Surjectivity of lambda−A and injectivity of lambda minus the constructed generator
identify the entire generator domain with D(A). Undo the scalar shift.

## Depends on

- [The infinitesimal generator of a C0 semigroup](semigroup-generator.md)

## Proof depends on

- [Generators have closed graphs and dense domains](semigroup-generator-closed-dense.md)
- [Resolvent powers and the semigroup growth bound](resolvent-power-laplace-formula.md)
- [Limit of commuting bounded-generator semigroups](commuting-bounded-generator-limit.md)

## Sources

- Ralph S. Phillips, On the generation of semigroups of linear operators, Pacific Journal of Mathematics 2 (1952), 343–369, DOI 10.2140/pjm.1952.2.343 — [checked edition](https://msp.org/pjm/1952/2-3/pjm-v2-n3-p09-s.pdf), Theorem 4.2 and its full proof, printed pp.361–362; §4 Laplace resolvent formula, p.367.
- Günter Lumer and Ralph S. Phillips, Dissipative operators in a Banach space, Pacific Journal of Mathematics 11 (1961), 679–698, DOI 10.2140/pjm.1961.11.679 — [checked edition](https://msp.org/pjm/1961/11-2/pjm-v11-n2-p19-s.pdf), Theorem 3.1 invokes the Hille–Yosida criterion in the contraction case, printed pp.686–687.
