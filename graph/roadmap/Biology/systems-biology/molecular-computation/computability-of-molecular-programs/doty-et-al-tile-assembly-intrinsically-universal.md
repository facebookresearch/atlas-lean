# Doty-Lutz-Patitz-Schweller-Summers-Woods theorem: the abstract tile assembly model is intrinsically universal at temperature 2

A single temperature-two tile set can simulate every tile assembly system, at any temperature, up to spatial rescaling: the abstract tile assembly model is intrinsically universal.

Let a tile assembly system $\mathcal T=(T,\sigma,\tau)$ have finite tile set $T$, seed assembly $\sigma$ and temperature $\tau\ge1$. A system $\mathcal U$ simulates $\mathcal T$ at scale $m$ if there is a representation function $R$ mapping $m\times m$ blocks of assemblies of $\mathcal U$ to tiles of $T$ or empty, such that $R$ maps producible assemblies of $\mathcal U$ onto producible assemblies of $\mathcal T$, terminal ones onto terminal ones, and one-step growth of $\mathcal T$ is followed and modelled by growth of $\mathcal U$.

**Theorem (Doty, Lutz, Patitz, Schweller, Summers and Woods, 2012).** Under the hypotheses above, there is a tile set $U$ such that for every tile assembly system $\mathcal T$ there are a seed $\sigma_{\mathcal T}$ and a scale $m_{\mathcal T}$ for which $(U,\sigma_{\mathcal T},2)$ simulates $\mathcal T$ at scale $m_{\mathcal T}$:

$$
\exists\,U\ \forall\,\mathcal T\ \exists\,\sigma_{\mathcal T},m_{\mathcal T}:\quad (U,\sigma_{\mathcal T},2)\ \text{simulates}\ \mathcal T\ \text{at scale}\ m_{\mathcal T}.
$$

The scale depends on $\mathcal T$, while $U$ and the temperature $2$ are fixed; the seed of $U$ encodes the tile set and glue table of $\mathcal T$.

## Depends on

None.

## Proof depends on

- [Simulation of single-tape Turing machines by three-counter and four-counter machines](../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-four-counter-tm-simulation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tile assembly systems and simulation up to rescaling via representation functions.
2. Encoding of an arbitrary tile set, glue table and temperature in the seed.
3. Supertiles that compute attachment decisions of $\mathcal T$ by bounded computations, respecting cooperation.
4. Proof that producible and terminal assemblies correspond under the representation function.

## Sources

- [D. Doty, J. H. Lutz, M. J. Patitz, R. T. Schweller, S. M. Summers and D. Woods, *The tile assembly model is intrinsically universal*, Proceedings of the 53rd IEEE Symposium on Foundations of Computer Science (2012), 302-310.](https://doi.org/10.1109/FOCS.2012.76)
