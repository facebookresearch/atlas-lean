# Idempotent adjunctions in a triple have the same interchange composite

Let $L,G:\mathcal D\to\mathcal C$ and $F:\mathcal C\to\mathcal D$ form an adjoint triple
$L\dashv F\dashv G$. Write $\alpha,\beta$ for the unit and counit of $L\dashv F$ and
$\eta,\epsilon$ for those of $F\dashv G$.

Assume both adjunctions are idempotent. An adjunction $A\dashv B$ with unit $u$ and counit $v$
is idempotent when $Au$ and $vA$ are two-sided inverses, equivalently when $uB$ and $Bv$ are
two-sided inverses. Then the two natural transformations $LFG\to GFL$ agree:

$$
G\alpha\circ\beta G=\eta L\circ L\epsilon.
$$

Neither full faithfulness of $F$ nor any limit or topos hypothesis is imposed. Reflections and
coreflections give special cases because their adjunctions are idempotent.

## Depends on

- [Adjoint triple](../adjoint-triple.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, §2, the idempotent-adjunction definition and Lemma 2.1.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
