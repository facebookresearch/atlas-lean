# Restriction and the derivative sequence for real-line hyperfunctions

For open $I\subseteq\mathbb R$, take a complex neighborhood $U$, meaning an open subset of $\mathbb C$ with $U\cap\mathbb R=I$. Write $\mathcal O$ for holomorphic functions, and use the quotient

$$
\mathcal B(I)=\mathcal O(U\setminus I)/\mathcal O(U),\qquad D[F]=[F'].
$$

The denominator denotes the image under restriction. For open $J\subseteq I$ put $V=U\setminus(I\setminus J)$. Then $V$ is a complex neighborhood of $J$ and $V\setminus J=U\setminus I$. The map

$$
\rho_{I,J}:\mathcal B(I)\longrightarrow\mathcal B(J),\qquad [F]\longmapsto[F],
$$

using $U$ on the left and $V$ on the right, is complex linear and independent of $U$ under the canonical neighborhood identifications. These maps make $\mathcal B$ a presheaf: $\rho_{I,I}$ is the identity and $\rho_{J,K}\circ\rho_{I,J}=\rho_{I,K}$ for open $K\subseteq J\subseteq I$.

Let $\mathrm{LC}(I)$ be the complex vector space of locally constant functions $c:I\to\mathbb C$. The class $\iota_I(c)$ is represented on the neighborhood $\{z:\operatorname{Re}z\in I\}$, away from the real axis, by

$$
F_c(z)=
\begin{cases}
c(\operatorname{Re}z) & \operatorname{Im}z>0,\\
0 & \operatorname{Im}z < 0.
\end{cases}
$$

Thus the jump is the upper constant minus the lower one, and it may vary between components of $I$. The sequence

$$
0\longrightarrow\mathrm{LC}(I)\xrightarrow{\iota_I}\mathcal B(I)
\xrightarrow{D}\mathcal B(I)\longrightarrow0
$$

is a short exact sequence of complex vector spaces for every open $I$: $\iota_I$ is injective, its image is the kernel of $D$, and $D$ is surjective. Both $\iota_I$ and $D$ commute with restriction, using ordinary restriction on locally constant functions. All three spaces are zero for $I=\varnothing$.

## Depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [Neighborhood independence of hyperfunctions](hyperfunction-neighborhood-independence.md)
- [Presheaves on a space](../../../Topology/sheaves-on-spaces/presheaves-on-a-topological-space/presheaves-on-a-space.md)
- [Locally constant functions](../../../Topology/function-spaces/locally-constant-functions/locally-constant-functions.md)
- [Exactness of two consecutive linear maps](../../../Algebra/modules/exactness-of-two-linear-maps.md)

## Proof depends on

- [A holomorphic function on an open disc has a primitive](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/square-roots-of-meromorphic-functions/primitive-on-an-open-disc.md)
- [A function with zero derivative on a region is constant](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md)
- [Cauchy–Goursat on a filled triangle](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-goursat-on-a-filled-triangle.md)
- [Primitives by integration along segments](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/vanishing-triangle-integrals-give-a-primitive-by-integration-along-segments.md): on each half-plane separately.
- [Equality of continuous maps on a dense set](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Expansion

Check that the local jump of a class killed by $D$ is independent of both the representative and the local primitive. Distinguish primitives on the half-planes from a primitive on a neighborhood of $I$.

## Sources

The restriction law and the exact sequence are derived here. The references are background on hyperfunctions and boundary values.

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §9.7 (not read; unverified).
