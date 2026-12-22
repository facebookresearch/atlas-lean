# Testing the arrow of a comma object

Given functors $L:A\to T$ and $R:B\to T$ and a morphism property $W$ in $T$, the induced object property on the comma category accepts $(a,b,h:L(a)\to R(b))$ exactly when $h$ satisfies $W$.

## Idea

In the slice over one object, this filters objects by their structure maps. The same test works when both ends vary.

## Statements

- [An arrow predicate on comma objects](definition.md) (`CategoryTheory.MorphismProperty.commaObj`)
