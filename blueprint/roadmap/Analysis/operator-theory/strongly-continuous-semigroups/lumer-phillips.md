# The Lumer–Phillips generator criterion

A densely defined linear operator A on a real or complex Banach space generates a C0
contraction semigroup if and only if it is dissipative and lambda0 I−A is onto for some
lambda0>0. The hypotheses imply that A is closed and every lambda>0 is a resolvent
parameter with norm at most1/lambda.

## Proof sketch

Dissipativity gives an inverse bound1/lambda on the range; an onto parameter therefore
gives a bounded everywhere-defined inverse and closedness. The resolvent identity
propagates onto-ness along the positive half-line with the same bound. The Hille–Yosida
criterion with M=1 then gives the contraction semigroup. Conversely the derivative of
the contraction inequality gives dissipativity, and the Laplace resolvent gives the
range condition.

## Depends on

- [Dissipative operators on Banach spaces](banach-dissipative-operator.md)
- [The infinitesimal generator of a C0 semigroup](semigroup-generator.md)

## Proof depends on

- [The Banach-space Hille–Yosida criterion](banach-hille-yosida.md)
- [The Laplace resolvent of a C0 semigroup](laplace-resolvent.md)

## Sources

- Günter Lumer and Ralph S. Phillips, Dissipative operators in a Banach space, Pacific Journal of Mathematics 11 (1961), 679–698, DOI 10.2140/pjm.1961.11.679 — [checked edition](https://msp.org/pjm/1961/11-2/pjm-v11-n2-p19-s.pdf), Theorem 3.1 and its full proof, printed pp.686–687.
