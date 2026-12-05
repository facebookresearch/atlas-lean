# Radial neighbourhoods of a cone vertex section

Let $Z$ be paracompact Hausdorff and let $Y$ be any space. Use the uniform-apex open cone $C(Y)$. For every open neighbourhood $V$ of $Z\times\{*\}$ in $Z\times C(Y)$ there is a continuous function $f\colon Z\to(0,\infty)$ such that

$$V_f=(Z\times\{*\})\cup\{(z,y,t):0<t<f(z)\}\subseteq V.$$

The sets $V_f$ form a cofinal system of neighbourhoods when ordered by reverse inclusion, with $V_f\cap V_g=V_{\min(f,g)}$. Each is homeomorphic to $Z\times C(Y)$ by leaving $Z$ and $Y$ fixed and rescaling the positive radial coordinate by $t\mapsto f(z)t/(1+t)$, fixing the vertex section. If $Y$ is stratified, this is a stratified homeomorphism for the induced cone stratification.

## Depends on

- [Conical stratification](../conical-stratification.md), for the uniform-apex cone and its labels.

## Proof

Each $z\in Z$ has an open neighbourhood $W_z$ and a radius $r_z>0$ for which the whole radial slab over $W_z$ lies in $V$. Take a locally finite partition of unity $\{\psi_z\}$ subordinate to this cover and let $f(w)=\sum_z\psi_z(w)r_z$. At each $w$ the value is positive and no larger than the largest radius from a nonzero summand at $w$; the corresponding slab contains all radii below $f(w)$. The sets $V_f$ are open by continuity of $f$, including at the apex. The inverse radial rescaling is $s\mapsto s/(f(z)-s)$ on $V_f$ off the vertex. Both scalings are continuous at the vertex because $f$ is positive and locally bounded above and away from zero. Minima give the intersection statement.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Lemma A.5.12, Remark A.5.13 and the final chart rescaling in the proof of Lemma A.5.16. As in the paracompact-space convention used there, the base admits partitions of unity subordinate to open covers.
- The mathlib Community, [*mathlib4*, `PartitionOfUnity.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/PartitionOfUnity.lean#L624-L630), `PartitionOfUnity.exists_isSubordinate`, for existence of the locally finite subordinate partition in the normal paracompact setting.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Lemma 7.1.5.7, proof pp. 706–707, for the positive weighted-radius function built from local slab bounds and a subordinate locally finite partition of unity. Apply the same construction to the bounds in the uniform-apex cone; the explicit rescaling above does not require a compact link.
