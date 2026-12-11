# Quasieverywhere order on an open set

Let $1<p<\infty$, $n\ge1$, and let $O\subseteq\mathbb R^n$ be open. Suppose that $u,v:O\to[-\infty,+\infty]$ are $p$-quasicontinuous. If $u\le v$ Lebesgue-almost everywhere on $O$, then

$$
\operatorname{cap}_p\{x\in O:u(x)>v(x)\}=0.
$$

Thus the order holds $p$-quasieverywhere in $O$. Quasicontinuity on $O$ means that, outside an open exceptional set of arbitrarily small ambient Sobolev $p$-capacity, the restriction to the remainder of $O$ is finite and continuous in the subspace topology. Neither function is required to be a Sobolev function.

For any $A\subseteq\mathbb R^n$, $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $|\nabla w|$ is the Euclidean length of the weak gradient; the empty infimum is $+\infty$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof sketch

Fix $\varepsilon>0$. By subadditivity, the exceptional open sets for $u$ and $v$ can be chosen with union $G$ of capacity less than $\varepsilon$. On $O\setminus G$ both functions are real and continuous, so $(u-v)_+=\max(u-v,0)$ is continuous there. Its positive set is relatively open and Lebesgue-null. Since $O$ is open, this set has the form $U\setminus G$ for some open $U\subseteq O$. No subtraction of infinite values on $G$ is needed.

The full violation set is contained in $G\cup U$. Every admissible test for $G$ is also admissible for $G\cup U$: enlarge its open neighborhood by $U$; the only additional points not already in that neighborhood lie in the null set $U\setminus G$. Consequently $\operatorname{cap}_p(G\cup U)=\operatorname{cap}_p(G)<\varepsilon$. Monotonicity and arbitrariness of $\varepsilon$ give the claim. The role of quasicontinuity is to make the null violation set relatively open on $O\setminus G$; a Lebesgue-null set alone need not have capacity zero.

## Proof depends on

- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): write the positivity set on the common continuity set as the intersection with an ambient open set.

## Expansion

Supply finite subadditivity of the inhomogeneous Sobolev capacity (Theorem 4.4), used to choose a common exceptional open set.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.3, Remarks 4.28(1–2) and the open-set argument preceding them, p. 108](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111); [Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
