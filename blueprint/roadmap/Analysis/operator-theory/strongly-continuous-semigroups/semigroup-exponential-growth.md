# Exponential bounds for a C0 semigroup

For every C0 semigroup T there are M≥1 and real omega such that ||T(t)||≤M exp(omega*t)
for every t≥0.

## Proof sketch

Uniform boundedness gives K≥1 bounding ||T(t)|| on [0,1]. Write t as a sum of at most
floor(t)+1 terms from that interval and use the semigroup law, giving K^(floor(t)+1)≤K
exp((log K)t). The zero space satisfies the assertion directly.

## Depends on

- [Strongly continuous operator semigroups](strongly-continuous-semigroup.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- Ralph S. Phillips, On the generation of semigroups of linear operators, Pacific Journal of Mathematics 2 (1952), 343–369, DOI 10.2140/pjm.1952.2.343 — [checked edition](https://msp.org/pjm/1952/2-3/pjm-v2-n3-p09-s.pdf), §4 logarithmic subadditive weight (34) and hypothesis (H), printed p.359.
