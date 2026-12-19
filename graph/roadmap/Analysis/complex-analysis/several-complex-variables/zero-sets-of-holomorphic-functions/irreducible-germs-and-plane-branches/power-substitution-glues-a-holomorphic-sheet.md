# A power substitution glues a holomorphic sheet over a punctured disc

**Lemma (Lebl, §6.7, sector-gluing step in the proof of Theorem 6.7.6, p. 195).** Let $r>0$, let $D=\{z\in\mathbb C:|z|<r\}$, and put $D^\times=D\setminus\{0\}$. Suppose $Y\subset D^\times\times\mathbb C$ is a complex submanifold and the projection $(z,w)\mapsto z$ is a covering with $m\ge 1$ sheets that is locally biholomorphic. Then there are an integer $k\ge 1$ and a holomorphic function $h$ on $0<|\xi|<r^{1/k}$ such that $(\xi^k,h(\xi))\in Y$ throughout that punctured disc.

## Proof

Make a cut along $N=D\cap(-\infty,0]$. The slit disc $D\setminus N$ is simply connected and locally path-connected. Each connected component above it covers the slit disc: paths lift from any point of the component, and over a small disc each sheet lies in a single component. The projection on that component is therefore a homeomorphism. Its inverse is holomorphic because it agrees locally with an inverse of the given local biholomorphism. Denote the second coordinates of these sheets by $\alpha_1,\ldots,\alpha_m$. Near any nonzero point of the cut, the local inverse sheets match the labels on the upper side with those on the lower side. This matching is locally constant along the cut away from zero, so every counterclockwise crossing gives the same permutation $\sigma$ of the labels.

Choose $k\ge 1$ with $\sigma^k=\mathrm{id}$. The rays where $\xi^k\in N$ divide the punctured parameter disc into $k$ sectors. Start with $h(\xi)=\alpha_1(\xi^k)$ in the sector containing the positive real axis. In counterclockwise order, replace the index $j$ by $\sigma(j)$ at each ray. The two formulas on either side of a ray agree with the same local holomorphic continuation across it. After a full turn the label returns to $1$, so the formulas glue to a single holomorphic function with the required graph.

## Proof depends on

- [A connected covering of a simply connected, locally path-connected space is a homeomorphism](../../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/is-homeomorph-of-locally-path-connected.md).
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md): use a positive power for which the sheet permutation is the identity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.7, proof of Theorem 6.7.6, p. 195 (the slit disc, sheet permutation, and sector gluing before extension at zero); Figure 6.9, p. 196.
