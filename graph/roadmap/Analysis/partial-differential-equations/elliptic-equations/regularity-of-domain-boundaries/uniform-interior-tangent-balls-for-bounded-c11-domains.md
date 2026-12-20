# Uniform interior tangent balls for bounded $C^{1,1}$ domains

Let $D$ be a bounded domain in Euclidean $\mathbb R^n$ with $C^{1,1}$ boundary: locally the boundary is a graph with Lipschitz continuous gradient. There is a single $r>0$ such that for every $p\in\partial D$ one can choose a center $a_p\in D$ satisfying

$$
B(a_p,r)\subseteq D,\qquad |p-a_p|=r.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is open and connected.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): boundedness means containment in a ball of finite radius.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [`C^{1,1}` boundary](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/has-c11-boundary.md)
- [Interior sphere condition at a boundary point](interior-sphere-condition-at-a-boundary-point.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the boundary is compact.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): the proof takes the smallest of the radii from finitely many boundary neighborhoods.

## Expansion

- Prove that if, after a rigid motion taking $p\in\partial D$ to $0$, the set $D$ coincides near $0$ with the region below the graph of a function $\varphi$ on the closed ball $\bar B_\rho(0)\subset\mathbb R^{n-1}$ with $\varphi(0)=0$, $\nabla\varphi(0)=0$ and $\nabla\varphi$ Lipschitz with constant at most $1/s$, then $|\varphi(x')|\le\frac{\max_{|y'|\le|x'|}|\nabla\varphi(y')|^2+1}{2s}\,|x'|^2$ for all $x'$ with $|x'|<\rho$ (Lewicka and Peres, 2019, authors' PDF of 22 January 2019, Section 4, Lemma 6(ii) and (4.1), pp. 5–6).
- Prove that under the same hypotheses, with $\delta=s/\bigl(\max_{\bar B_\rho(0)}|\nabla\varphi|^2+1\bigr)$, every point of the graph of $\varphi$ lies at distance at least $\delta$ from $(0,-\delta)$ (Lewicka and Peres, 2019, authors' PDF of 22 January 2019, Section 4, proof of Lemma 6, (4.4), p. 6).
- Prove that, with $h>0$ such that the rotated $D$ coincides with the region below the graph of $\varphi$ inside the cylinder $B_\rho(0)\times(-h,h)$, and with $\delta_0=\min\bigl\{s/\bigl(\max_{\bar B_\rho(0)}|\nabla\varphi|^2+1\bigr),\rho,h/2\bigr\}$, the open ball of radius $\delta_0$ centred at $(0,-\delta_0)$ lies in that region (stated without proof in Lewicka and Peres, 2019, authors' PDF of 22 January 2019, Section 4, Lemma 6 and its proof, pp. 5–6).
- Prove that every $p\in\partial D$, with chart radius $\rho$ and height $h$ as above, has a radius $\eta>0$ such that for every $q\in\partial D\cap B_\eta(p)$, after a rigid motion taking $q$ to $0$, the rotated $D$ coincides inside the cylinder $B_{\rho/2}(0)\times(-h/2,h/2)$ with the region below the graph of a $C^1$ function $\varphi_q$ on $\bar B_{\rho/2}(0)$ with $\varphi_q(0)=0$ and $\nabla\varphi_q(0)=0$ (stated without proof in Lewicka and Peres, 2019, authors' PDF of 22 January 2019, Section 4, proof of Lemma 7, p. 6).
- Prove that $\eta$ can be chosen so that one radius $\delta_0>0$ serves every $q\in\partial D\cap B_\eta(p)$: in the chart at $q$ from the previous step, the open ball of radius $\delta_0$ centred at $(0,-\delta_0)$ lies in the rotated $D$ (stated without proof in Lewicka and Peres, 2019, authors' PDF of 22 January 2019, Section 4, proof of Lemma 7, p. 6).
- Prove that a subset of $\mathbb R^n$ is compact if and only if it is closed and bounded ([Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)).
- Prove that every open cover of a compact set has a finite subcover ([Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)).
- Prove that if $q\in\partial D$, $B(a,\delta_0)\subseteq D$ and $|q-a|=\delta_0$, then for every $r$ with $0<r\le\delta_0$ the point $a_r=q+\tfrac{r}{\delta_0}(a-q)$ satisfies $B(a_r,r)\subseteq D$ and $|q-a_r|=r$ (used without proof in Lewicka and Peres, 2019, authors' PDF of 22 January 2019, Section 4, proof of Lemma 7, p. 6).

## Sources

- Marta Lewicka and Yuval Peres, [*Which domains have two-sided supporting unit spheres at every boundary point?*, §4, Lemma 7](https://sites.pitt.edu/~lewicka/preprints/C11_supportingsphere3.pdf#page=6), *Expositiones Mathematicae* **38** (2020), 548–558. In the authors’ 22 January 2019 PDF, p. 6, Lemma 7 gives a single positive radius for condition $(S_r)$ on a bounded $C^{1,1}$ domain. The page states the interior-ball part of [$(S_r)$, §1, p. 1](https://sites.pitt.edu/~lewicka/preprints/C11_supportingsphere3.pdf#page=1).
