# Colimits in a cocartesian unstraightening

Let $K$ be a small simplicial set and $p:E\to B$ a cocartesian fibration of
$\infty$-categories. Assume that each fiber $E_b$ admits $K$-indexed colimits
and that each transport functor $u_!:E_b\to E_{b'}$ preserves them. Let
$D:K\to E$ be a diagram and let $\beta:K^{\triangleright}\to B$ be a colimit
cocone of $pD$ with vertex $b$.

Lift the natural transformation $pD\to\operatorname{const}_b$ specified by
$\beta$ to a pointwise cocartesian transformation $D\to D_\beta$. Thus
$D_\beta:K\to E_b$ is the coherently transported diagram, with
$D_\beta(k)\simeq(\beta_k)_!D(k)$. Take a colimit cocone of $D_\beta$ in $E_b$
with vertex $L$. Composing with the transport gives a colimit cocone of $D$
in $E$ lying over $\beta$, with vertex $L$. In particular, if $E=\int_B F$
is the cocartesian unstraightening of $F:B\to\operatorname{Cat}_\infty$, the
colimit is the object over $b$ given by $\operatorname{colim}_{F(b)}D_\beta$;
its legs are the cocartesian transports followed by the fiber colimit legs.

## Proof sketch

Apply the fiber criterion for relative colimits to the chosen cocone of
$D_\beta$: transport along every edge out of $b$ preserves it, so the cocone
is a $p$-colimit. The extension construction for a cocartesian lift of a
base cocone gives a cocone on $D$ over $\beta$ and a pointwise
cocartesian comparison to the fiber cocone whose edge at the vertex is the
identity on $L$. The relative-colimit property is invariant under this
comparison. Finally, for $E\xrightarrow{p}B\to *$, a $p$-colimit cocone
whose image is a colimit cocone of $B$ is a colimit cocone of $E$.

## Depends on

- [Cocartesian fibration](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [Straightening and base change for dependent families](straightening-dependent-families.md)

## Expansion

Bind the pointwise cocartesian lift of the natural transformation and its coherent extension over the given cone. Then bind the fiber criterion for relative colimits, invariance under the pointwise cocartesian comparison fixing the vertex, and composition of relative colimits for the given colimit cocone in the base.

## Sources

- Jacob Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170,
  Princeton University Press, 2009, [author's edition](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=284),
  Corollary 4.3.1.11 and its proof, pp. 266–267, for the transported diagram and
  the cocone over the chosen base cocone; Propositions 4.3.1.9–10, pp. 264–266,
  for comparison and the fiber criterion; Proposition 4.3.1.5(2), p. 261,
  for passage to a colimit in the total category.
