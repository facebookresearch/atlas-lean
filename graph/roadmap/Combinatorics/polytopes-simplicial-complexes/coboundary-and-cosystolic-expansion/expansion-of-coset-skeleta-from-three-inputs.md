# Three sufficient conditions for expansion of the coset skeleta

Let $d\ge3$ be an integer, $p$ an odd prime and $n=2d$. Use the cyclic transvection construction over $\mathbb F_p[t]$. For a finite pure complex $T$, use cochains over $\mathbb F_2$ with the subface sum $\delta_i$ modulo two, $Z^i=\ker\delta_i$, $B^0$ the constants and $B^{i+1}=\operatorname{im}\delta_i$. The norm $\|\cdot\|_T$ is the support probability under a uniform top face and then a uniform subface of the cochain degree. For nonempty $A$ in that degree write $d_T(f,A)=\min_{a\in A}\|f-a\|_T$.

Suppose all three conditions hold:

1. In the coset complex of $U$ with subgroups $H_c$ before reduction, the finite-support simplicial chains over $\mathbb F_2$ are exact in degrees $0\le j<n-1$, using the sum of vertex coefficients as augmentation in degree zero. Faces have distinct types and a common coset representative; the boundary sums the single-vertex deletions.
2. For $a\in\{n-1,n\}$, $0<i<d$ and $k\ge1$, put $C_{a,i}(k)$ equal to the cokernel of the map

    $$
    H_i(\Gamma_a(k);\mathbb F_2)\longrightarrow H_i(\Gamma_{a+1}(k);\mathbb F_2)
    $$

    induced by adjoining a final diagonal entry one. Here $\Gamma_a(k)$ consists of the determinant-one polynomial matrices of size $a$ equal to the identity modulo $t^k$, and $H_i$ denotes group homology with trivial coefficients. The cokernel is the target modulo the image. For each such $a,i,k$ there is an integer $l\ge k$ for which the map $C_{a,i}(l)\to C_{a,i}(k)$ induced by the inclusions of the congruence subgroups is zero.
3. There exists $\eta>0$ such that on every $T=Y_{p,n,k}^{(n-1)}$ with $k\ge2$, every $i$-cochain $f$ for $0\le i<n-1$ satisfies $\eta d_T(f,Z^i(T))\le\|\delta_i f\|_T$.

Then there is one $\epsilon>0$ such that for every integer $m\ge0$, on $X=X_{p,n,d,m}$ every $i$-cochain $f$ for $0\le i<d$ satisfies

$$
\epsilon d_X(f,B^i(X))\le\|\delta_i f\|_X.
$$

## Depends on

- [Coset complexes from cyclic transvections](../coset-skeleta/cyclic-transvection-coset-complexes.md)
- [Pure weighted simplicial complexes and their face distributions](../local-spectral-high-dimensional-expanders/pure-weighted-complex.md)
- [Cochains and the coboundary operator over F₂](cochains-coboundary.md)
- [Coboundary expansion of a simplicial complex](coboundary-expansion.md)

## Proof depends on

- [Coboundary estimate on a skeleton](coboundary-estimate-on-a-skeleton.md)
- [Growth and vertex incidence for coset skeleta](../coset-skeleta/growth-and-incidence-of-coset-skeleta.md)

## Expansion

Separate the vanishing of positive-degree cohomology on the finite quotient from the ambient estimate for distance to cocycles, as in `finiteCosetComplex_positive_cohomology` and `ambient_cosystolic_of_skeleton`.

## Sources

- [Exactness condition](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Resolution.lean#L375-L390), [stabilization cokernels and transition maps](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Stabilization.lean#L456-L484), [congruence subgroup inclusion by blocks](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Stabilization.lean#L24-L30) and [block convention](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Elementary.lean#L160-L180).
- [`UniformCosystolic` and `constructed_expansion_of_open_inputs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L658-L714), [positive-degree cohomology](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L568-L580) and [ambient estimate from the skeleton](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L631-L650).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
