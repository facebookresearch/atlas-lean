# The spear obstructs mono-continuity in sufficiently cohesive presheaf toposes

Let $p:\mathcal E=[\mathcal C^{\mathrm{op}},\mathbf{Set}]\to\mathbf{Set}$ be pre-cohesive
and sufficiently cohesive, with $\mathcal C$ small. Let $N$ be the constant natural number
object and $\Omega$ the subobject classifier. Form the **spear**

$$
N\times1\mathrel{\substack{\xrightarrow{1\times\top}\\[-2pt]
\xrightarrow{s\times\bot}}}N\times\Omega\longrightarrow R,
$$

where $s$ is successor and $\top,\bot:1\to\Omega$ are the two truth-value maps.
Then $R$ is connected, but $R^N$ is not connected. In particular the comparison
$\gamma_{R,N}:p_!(R^N)\to(p_!R)^N\cong1$ is not monic, so mono-continuity fails.

The obstruction is concrete: $R(C)$ consists of pairs $(n,S)$ with $S$ a non-maximal
sieve on $C$. The signature $\Xi_C(n,S)=n$ changes by at most one under a restriction.
Boundedness of the coordinatewise signature of an element of $(R^N)(C)$ is therefore
preserved in both directions along restrictions and along finite zigzags. The constant-zero
point and the point induced by $N\to R$ have respectively bounded and unbounded signatures,
so they lie in distinct connected components.

The base $\mathbf{Set}$ and its infinite natural number object are essential to this
argument; it is not an obstruction over the category of finite sets.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Sufficiently cohesive category](../categories-of-cohesion/sufficient-cohesion.md)
- [Mono-continuity](mono-continuity.md)
- [Exponential comparison](../../../monoidal-categories/cartesian-closed-functors/exponential-comparison.md)
- [Natural number object](../../../morphism-and-object-properties/natural-number-objects/natural-number-object.md)
- [Grothendieck topologies](../../../sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

- [Sufficient cohesion and connectedness of the truth-value object](../categories-of-cohesion/sufficient-cohesion-of-a-topos.md)

## Sources

- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29 (2014),
  542–568, Corollary 5.4, Definition 6.3, Corollary 6.4, Lemmas 7.1–7.2 and Proposition 7.3.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, the paragraph following Proposition 3.4, for the mono-continuity version.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
