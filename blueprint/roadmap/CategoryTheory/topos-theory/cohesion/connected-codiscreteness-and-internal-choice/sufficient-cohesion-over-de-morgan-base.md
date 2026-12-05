# Sufficient cohesion over a De Morgan base

Let $p:\mathcal E\to\mathcal S$ be a pre-cohesive geometric morphism of elementary
toposes, and suppose the base $\mathcal S$ is De Morgan, satisfying the internal law
$\neg P\vee\neg\neg P=\top$. Then $p$ is sufficiently cohesive if and only if

$$
p_!p^!(2)\cong1,\qquad 2=1+1\text{ in }\mathcal S.
$$

Equivalently, the codiscrete object $p^!(2)$ is connected. Continuity is not required.
This is the pre-cohesive, De Morgan-base version of the codiscrete-two criterion, not a
claim that sufficient cohesion and CC are equivalent over every base.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [De Morgan topos](base-logic/de-morgan-topos.md)
- [Sufficiently cohesive category](../categories-of-cohesion/sufficient-cohesion.md)

## Proof depends on

- [Sufficient cohesion and connectedness of the truth-value object](../categories-of-cohesion/sufficient-cohesion-of-a-topos.md)

## Related result

- [Lawvere's full-cohesion criterion with injective two](../categories-of-cohesion/sufficient-cohesion-with-injective-two.md).
  It gives the same codiscrete-two criterion under full cohesion and injectivity of $2$;
  the present source uses a pre-cohesive De Morgan base and explicitly dispenses with
  Continuity in that proof.

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Proposition 3.4 and its proof, which explicitly dispenses with Continuity
  in the proof of Lawvere's Corollary.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
