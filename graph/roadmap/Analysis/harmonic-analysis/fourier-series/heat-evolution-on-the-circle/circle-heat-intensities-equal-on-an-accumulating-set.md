# Equal circle heat intensities on a set with an accumulation point are equal everywhere

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with probability measure $d\mu=dx/(2\pi)$, let $\kappa>0$, and for $f\in L^2(\mu;\mathbb C)$ let $a_n=\int_{\mathbb T}f(x)e^{-inx}\,d\mu(x)$, $n\in\mathbb Z$. Let $g\in L^2(\mu;\mathbb C)$ as well, let $t>0$, and let $u_f(t,\cdot)$, $u_g(t,\cdot)$ be the continuous heat profiles of [Circle heat profiles and their intensities at positive times extend to entire functions](entire-extension-of-circle-heat-profiles.md). Let $S\subseteq\mathbb T$ have an accumulation point in $\mathbb T$. If $|u_f(t,x)|^2=|u_g(t,x)|^2$ for every $x\in S$, then $|u_f(t,x)|^2=|u_g(t,x)|^2$ for every $x\in\mathbb T$.

## Depends on

- [Circle heat profiles and their intensities at positive times extend to entire functions](entire-extension-of-circle-heat-profiles.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Identity theorem for agreement on a sequence](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): with $U=\mathbb C$, for the two entire intensities.
- [Coinduced topology and the quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md): $\mathbb T$ carries the quotient topology of $\mathbb R\to\mathbb T$, so the projection restricted to an open interval of length $2\pi$ is a homeomorphism onto its image.
- An accumulation point $s$ of $S$ in $\mathbb T$ lifts to a real $\tilde s$ that is the limit of distinct real lifts $\tilde s_j\ne\tilde s$ of points of $S$, since the projection $\mathbb R\to\mathbb T$ is a homeomorphism near $\tilde s$ (plain text).

## Expansion

- Formalize the propagation of equal circle heat intensities from a set with an accumulation point.

## Sources

- The result is derived here.
