# The Laplace resolvent of a C0 semigroup

If ||T(t)||≤M exp(omega*t), its generator G has (lambda I−G)^(-1)x=integral_0^infinity
exp(−lambda*t)T(t)x dt for every real lambda>omega. The integral is Bochner convergent
and the inverse norm is at most M/(lambda−omega).

## Proof sketch

The growth bound gives norm integrability. Integrate the generator derivative identity
by parts first on D(G), then use closedness and finite time averages to prove that the
integral maps E into D(G) and is a two-sided inverse. The integral norm gives the
estimate.

## Depends on

- [The infinitesimal generator of a C0 semigroup](semigroup-generator.md)

## Proof depends on

- [Generators have closed graphs and dense domains](semigroup-generator-closed-dense.md)

## Sources

- Ralph S. Phillips, On the generation of semigroups of linear operators, Pacific Journal of Mathematics 2 (1952), 343–369, DOI 10.2140/pjm.1952.2.343 — [checked edition](https://msp.org/pjm/1952/2-3/pjm-v2-n3-p09-s.pdf), Laplace resolvent formula in the proof of Theorem 4.4, printed p.367.
