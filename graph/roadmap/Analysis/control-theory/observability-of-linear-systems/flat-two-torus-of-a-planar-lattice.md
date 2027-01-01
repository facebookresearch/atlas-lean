# The flat two-torus of a planar lattice

Let $g_1,g_2\in\mathbb R^2$ be linearly independent, and let $\Gamma=\mathbb Zg_1+\mathbb Zg_2$ be the full-rank lattice with basis $g_1,g_2$. The *flat torus* of $\Gamma$ is the quotient group $X=\mathbb R^2/\Gamma$, written additively, with the quotient topology of the projection $\mathbb R^2\to X$; $z\in\mathbb R^2$ also denotes its class in $X$, and a function on $X$ is the same as a $\Gamma$-periodic function on $\mathbb R^2$. The map

$$\Phi:(\mathbb R/\mathbb Z)^2\to X,\qquad(s,t)\mapsto sg_1+tg_2,$$

is well defined, and the *probability Haar measure* $\mu$ of $X$ is the pushforward under $\Phi$ of the normalized Haar measure of the unit torus $(\mathbb R/\mathbb Z)^2$. Then $\Phi$ is an isomorphism of topological groups, $\mu$ is a translation-invariant probability measure on $X$, and $\mu$ does not depend on the chosen basis of $\Gamma$. In area terms, $\int_Xf\,d\mu=|\det(g_1,g_2)|^{-1}\int_Pf(z)\,dA(z)$ for every nonnegative measurable $f$ on $X$, where $P=\{sg_1+tg_2:0\le s,t<1\}$ and $dA$ is Lebesgue measure on $\mathbb R^2$; ordinary area measure on $X$ is $|\det(g_1,g_2)|\,\mu$. The *angular dual lattice* of $\Gamma$ is

$$\Lambda=\{k\in\mathbb R^2:k\cdot\gamma\in2\pi\mathbb Z\text{ for every }\gamma\in\Gamma\},$$

$2\pi$ times the integer-pairing dual of $\Gamma$, and for $k\in\Lambda$ the *character* $e_k(z)=e^{ik\cdot z}$ is a well-defined function on $X$.

## Depends on

- [Quotient group by a normal subgroup](../../../GroupTheory/group-basics/quotient-group.md)
- [Coinduced topology and the quotient topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Normalized Haar measure on the unit torus](../../../Analysis/harmonic-analysis/fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-sobolev-optimization-on-the-two-dimensio/unit-haar.md)
- [Dual lattice](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): $\Lambda$ is $2\pi$ times the dual of $\Gamma$.

## Proof depends on

- [Coinduced topology and the quotient topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md): continuity of $\Phi$ and of its inverse, both induced by linear maps of $\mathbb R^2$ carrying $\mathbb Z^2$ onto $\Gamma$ and back.
- [Uniqueness of the volume on a unit torus](../../../MeasureTheory/haar-measure/unit-add-torus-volume/eq-volume-of-is-add-left-invariant.md): a translation-invariant probability measure on $(\mathbb R/\mathbb Z)^2$ is its normalized Haar measure, which gives basis independence.
- [Pushforward of Haar measure by an invertible linear map](../../../Analysis/harmonic-analysis/modulation-spaces-and-uncertainty/linear-pushforward-of-haar-measure.md): the linear map $(s,t)\mapsto sg_1+tg_2$ pushes Lebesgue measure on $\mathbb R^2$ to $|\det(g_1,g_2)|^{-1}$ times Lebesgue measure.
- [From one period of Lebesgue measure to circle measure](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/circle-measure-from-one-period.md): the normalized measure of the unit torus is the image of Lebesgue measure on $[0,1)^2$.
- Coordinates in the basis $g_1,g_2$, a change of basis of $\Gamma$ by an integral matrix with integral inverse, and $e_k(z+\gamma)=e_k(z)$ for $k\in\Lambda$ and $\gamma\in\Gamma$ (plain text).

## Expansion

- Formalize the flat torus of a planar lattice with its probability Haar measure.

## Sources

- The definitions are the usual ones; the stated properties are derived here.
