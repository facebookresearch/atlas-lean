# Barthel-Sabarwal directional comparative statics

Reordering some coordinates of the choice space defines a direction in which maximizers can be compared. Directional quasisupermodularity and directional single crossing characterize maximizers moving in that direction, covering mixtures of complements and substitutes.

**Setting.** Let $\sigma\in\{-1,1\}^n$ and define $x\ge_\sigma y$ iff $\sigma_ix_i\ge\sigma_iy_i$ for all $i$; $(\mathbb{R}^n,\ge_\sigma)$ is a lattice with join $\vee_\sigma$ and meet $\wedge_\sigma$. Let $X\subseteq\mathbb{R}^n$ be a $\ge_\sigma$-sublattice, $T$ a poset and $f:X\times T\to\mathbb{R}$. Directional quasisupermodularity and directional single crossing are quasisupermodularity and single crossing with respect to $\ge_\sigma$.

**Theorem (Barthel and Sabarwal 2018).** $M(t,S)=\operatorname{argmax}_{x\in S}f(x,t)$ is nondecreasing in $(t,S)$ in the strong set order induced by $\ge_\sigma$, for all $\ge_\sigma$-sublattices $S\subseteq X$, if and only if $f$ is directionally quasisupermodular in $x$ and has directional single crossing in $(x;t)$. For $\sigma$ with $\sigma_k=1$ and $\sigma_i=-1$ for $i\ne k$, this says that the set of maximizers moves, in the strong set order, towards larger coordinate $k$ and smaller other coordinates; it does not compare every selection from tied maximizers.

## Expansion

- The linear map $x\mapsto(\sigma_ix_i)_i$ is an order isomorphism from $(\mathbb{R}^n,\ge_\sigma)$ to $\mathbb{R}^n$ with the componentwise order.
- Transport $f$, $X$ and $S$ through this map; directional conditions become ordinary quasisupermodularity and single crossing.
- Apply the Milgrom–Shannon characterization and transport the conclusion back.

## Depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)

## Proof depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)

## Sources

- [Barthel and Sabarwal (2018), Directional monotone comparative statics, Economic Theory 66, 557–591](https://doi.org/10.1007/s00199-017-1079-3)
