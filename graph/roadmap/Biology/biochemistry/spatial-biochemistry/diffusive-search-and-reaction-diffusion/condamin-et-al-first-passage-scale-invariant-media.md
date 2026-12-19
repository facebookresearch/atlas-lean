# Condamin-Benichou-Tejedor-Voituriez-Klafter theorem: mean first-passage times in confined scale-invariant media

In a confined scale-invariant medium, the mean first-passage time of a random walk from a source to a target scales with the volume times a power of their distance fixed by the walk and fractal dimensions.

Let a random walk move on a confined medium of $N$ sites with fractal dimension $d_f$ and walk dimension $d_w$ (mean squared displacement growing like $t^{2/d_w}$), in the source's class of scale-invariant media such as fractals and critical percolation clusters. Let $\langle T\rangle$ be the mean first-passage time from a source site to a target site at distance $r$, with $1\ll r$ and $r$ small compared with the confinement size.

**Theorem (Condamin, Benichou, Tejedor, Voituriez and Klafter, 2007).** Under the hypotheses above, the mean first-passage time satisfies the exact pseudo-Green-function representation of the source, from which:

$$
\langle T\rangle\ \propto\ \begin{cases}N\,r^{\,d_w-d_f}, & d_w>d_f\ \text{(compact exploration)},\\ N\,\log r, & d_w=d_f,\\ N, & d_w<d_f\ \text{(non-compact exploration)}.\end{cases}
$$

The pseudo-Green function is the renewal-type correction of the infinite-space Green function by the stationary measure; the proportionality constants depend on the medium but not on $N$ or $r$.

## Depends on

None.

## Proof depends on

- [The renewal sequence solves the renewal equation](../../../../Probability/point-processes/discrete-key-renewal-theorem-and-the-ladder-heig/is-renewal-solution-renewal-seq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random walks on confined fractal and disordered media.
2. Pseudo-Green function and the exact mean first-passage time representation via renewal arguments.
3. Scaling of the pseudo-Green function with distance.
4. Compact versus non-compact exploration regimes.

## Sources

- [S. Condamin, O. Benichou, V. Tejedor, R. Voituriez and J. Klafter, *First-passage times in complex scale-invariant media*, Nature 450 (2007), 77-80.](https://doi.org/10.1038/nature06201)
