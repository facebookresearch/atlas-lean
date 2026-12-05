# Internal choice implies Boolean logic

Let $\mathcal S$ be an elementary topos satisfying the internal axiom of choice:
for every epimorphism $e:A\to B$ and every $W\in\mathcal S$, the exponential morphism
$e^W:A^W\to B^W$ is epic.

Then $\mathcal S$ is Boolean: every subobject has a complement, equivalently the internal
Heyting algebra of truth values $\Omega$ is a Boolean algebra.
No well-pointedness, natural number object, Grothendieck or cohesion hypothesis is imposed.
The hypothesis does not say that every epimorphism has an external section.

## Depends on

- [Internal axiom of choice](base-logic/internal-axiom-of-choice.md)
- [Boolean topos](base-logic/boolean-topos.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VI.1,
  the discussion defining IAC and stating Diaconescu's theorem; Proposition 1 gives the
  Boolean characterizations, and Exercise VI.16 gives its proof.
- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, the proof of Theorem 9.3, citing Diaconescu's theorem.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
