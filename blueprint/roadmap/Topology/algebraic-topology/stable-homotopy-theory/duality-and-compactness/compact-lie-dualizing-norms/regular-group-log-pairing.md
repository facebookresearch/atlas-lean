# The equivariant logarithm duality pairing of a compact Lie group

Let $G$ be a compact Lie group, not necessarily connected. Choose an
$\operatorname{Ad}$-invariant inner product on its Lie algebra and a sufficiently
small closed invariant disk on which $\exp$ is an embedding. The exponential
collapse defines $\log:G_+\to S^{\operatorname{Ad}_G}$, sending the complement
of the open exponential disk to the basepoint. The pairing
$(x,y)\mapsto\log(x^{-1}y)$ induces after stabilization and adjunction a weak
equivalence of naive $(G\times G)$-spectra
$$
\Sigma^\infty_+G\longrightarrow F(\Sigma^\infty_+G,S^{\operatorname{Ad}_G}).
$$
Here the sphere on the right is the suspension spectrum of the representation
sphere. On both copies of $G_+$ the action is $(g,h)x=gxh^{-1}$; on the sphere
the first action is trivial and the second is the adjoint action. This asserts
a stable equivalence, not an equivalence of unstable mapping spaces.

## Proof sketch

Compactness allows averaging the inner product over $G$. The exponential
intertwines conjugation and the adjoint action, so the disk quotient does as
well. Replacing $(x,y)$ by $(gxh^{-1},gyh^{-1})$ conjugates $x^{-1}y$ by $h$;
under adjunction the function action is
$((g,h)f)(y)=\operatorname{Ad}_h f(g^{-1}yh)$. The neighborhood of the diagonal
used in the collapse is $(x,v)\mapsto(x,x\exp v)$ in the left-translation
trivialization of $TG$. Taking the disk quotient in that coordinate gives
Klein's tangential Atiyah-duality pairing. Its stabilized adjoint is an
underlying equivalence; since it is equivariant, it is an equivalence of
naive action spectra.

## Depends on

- [Spectra parametrized by a space](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Pushforward of a parametrized spectrum](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [Suspension spectra](../../suspension-spectra.md)
- [The derived function spectrum](../function-spectrum.md)
- [Lie group](../../../../../Geometry/differential-topology/lie-group.md)

## Proof depends on

- [The smash–function-spectrum adjunction](../../spectrum-models-and-adjunctions/smash-function-adjunction.md)

## Expansion

Identify the invariant exponential collapse with the tangential duality map
and then take the derived smash–function adjoint with both actions. A genuine
equivariant Atiyah-duality argument uses its own representation-embedding
and universe hypotheses, and needs a comparison of its map with this
naive-action pairing.

## Sources

- J. R. Klein, *The dualizing spectrum of a topological group*, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), Theorem 10.1, p. 448, and the logarithm/Atiyah-duality sketch on p. 449.
