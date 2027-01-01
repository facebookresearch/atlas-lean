# Homotopic closed paths have equal winding numbers

Suppose $U \subset \mathbb{C}$ is [open](../../../../Topology/topological-spaces/topological-space.md) and $\gamma_0$ and $\gamma_1$ are closed piecewise-$C^1$ paths in $U$ that are homotopic in $U$ as closed paths, that is, there is a continuous $H\colon[0,1]\times[0,1]\to U$ with $H(t,0)=\gamma_0(t)$, $H(t,1)=\gamma_1(t)$ and $H(0,s)=H(1,s)$ for all $s,t$. Then $n(\gamma_0; p) = n(\gamma_1; p)$ for all $p \in \mathbb{C} \setminus U$, where $n(\gamma;p)=\frac{1}{2\pi i}\int_\gamma\frac{dz}{z-p}$ is the winding number of $\gamma$ about $p$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Expansion

- Define, for a continuous closed path $\gamma\colon[a,b]\to\mathbb C$ and $p\notin\gamma([a,b])$, the winding number $n(\gamma;p)=(\theta(b)-\theta(a))/(2\pi)$, where $\theta\colon[a,b]\to\mathbb R$ is continuous with $\gamma(t)-p=|\gamma(t)-p|e^{i\theta(t)}$ for all $t$ (Lebl, 2026, §4.5, Definition 4.5.4, p. 111).
- Prove that for a continuous $\gamma\colon[a,b]\to\mathbb C$ and $p\notin\gamma([a,b])$, every argument $\theta_0$ of $\gamma(a)-p$ extends to a unique continuous $\theta$ with $\theta(a)=\theta_0$ and $\gamma(t)-p=|\gamma(t)-p|e^{i\theta(t)}$ for all $t$ (Lebl, 2026, §4.5, Lemma 4.5.3, pp. 110–111).
- Prove that for such $\theta$ and a closed piecewise-$C^1$ path $\gamma$, $(\theta(b)-\theta(a))/(2\pi)=\frac{1}{2\pi i}\int_\gamma\frac{dz}{z-p}$ (Lebl, 2026, §4.5, Lemma 4.5.3, pp. 110–111).
- Prove that for a continuous closed path $\gamma$ and $p\notin\gamma$, continuous closed paths uniformly close to $\gamma$ that avoid $p$ have the same winding number about $p$ as $\gamma$ (Lebl, 2026, §4.5, Lemma 4.5.5, p. 111).
- Prove that a [continuous map](../../../../Topology/topological-spaces/continuous-map.md) from a [compact](../../../../Topology/compactness/compact-subsets/compact-subset.md) metric space to a metric space is uniformly continuous (stated without proof in Lebl, 2026, §4.5, proof of Proposition 4.5.6, p. 111).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Proposition 4.5.6 (§4.5) and its proof.
