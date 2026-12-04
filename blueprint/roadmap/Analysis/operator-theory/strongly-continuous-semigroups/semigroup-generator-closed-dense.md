# Generators have closed graphs and dense domains

The generator G of every C0 semigroup on a real or complex Banach space is densely
defined and closed.

## Proof sketch

Time averages h^(-1)integral_0^h T(s)x ds converge to x and have derivative (T(h)x−x)/h,
proving density. For closedness use T(t)x−x=integral_0^t T(s)Gx ds on the generator
domain. If x_n→x and Gx_n→y, local operator bounds permit passage to the integral
identity; division by t and continuity at 0 identify Gx=y.

## Depends on

- [The infinitesimal generator of a C0 semigroup](semigroup-generator.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- Ralph S. Phillips, On the generation of semigroups of linear operators, Pacific Journal of Mathematics 2 (1952), 343–369, DOI 10.2140/pjm.1952.2.343 — [checked edition](https://msp.org/pjm/1952/2-3/pjm-v2-n3-p09-s.pdf), §4 paragraph following hypothesis(H), printed p.359.
- Günter Lumer and Ralph S. Phillips, Dissipative operators in a Banach space, Pacific Journal of Mathematics 11 (1961), 679–698, DOI 10.2140/pjm.1961.11.679 — [checked edition](https://msp.org/pjm/1961/11-2/pjm-v11-n2-p19-s.pdf), Theorem 3.1 and its necessity argument.
