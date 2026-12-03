# Graph Chart

The graph chart of a linear isomorphism `g : ℝⁿ ≃ₗ[ℝ] ℝᵏ × ℝⁿ⁻ᵏ`, as a partial equivalence
with source `chartSource g`, target the whole space of linear maps `ℝᵏ →L[ℝ] ℝⁿ⁻ᵏ`, forward map
`graphCoord g` and inverse `graphSubmodule g`.

## Reading a kernel in graph coordinates

A plane can be specified by equations instead of by a spanning frame. Let $V,W$ be finite-dimensional over $K=\mathbb R$ or $\mathbb C$, and $f_0:V\twoheadrightarrow W$. Put $A=\ker f_0$ and choose a complement $B$, so $f_0|_B$ is invertible. Write a nearby map as $f(x+y)=P x+Q y$, for $x\in A,y\in B$. As long as $Q$ is invertible its kernel is the graph of $-Q^{-1}P:A\to B$. In fact the maps over this graph chart have product coordinates

$$
  (P,Q)\longleftrightarrow (T,Q)=(-Q^{-1}P,Q),\qquad P=-QT.
$$

Thus taking the kernel on surjections is locally a **projection** onto graph coordinates; it is a real-analytic submersion (holomorphic over $\mathbb C$). The extra coordinate is an isomorphism $B\to W$, not the choice of an orthonormal basis. Postcomposing by $h\in GL(W)$ replaces $Q$ by $hQ$ without changing the plane. This calculation includes zero-dimensional factors.

This also distinguishes two kinds of duality. In a frame $M=\binom{I}{T}$ for a varying plane, its annihilator in the **linear dual** is given by linear equations with ordinary transpose. Its perpendicular for a positive inner product with matrix $N$ is instead the kernel of the full-rank matrix $M^*N$, where $*$ is transpose over $\mathbb R$ and conjugate transpose over $\mathbb C$. The latter kernel depends real analytically on the metric and plane. Even for the fixed standard Hermitian metric on $\mathbb C^2$, the perpendicular to the line spanned by $(1,z)$ is spanned by $(-\bar z,1)$. In these complex graph charts perpendicularity is anti-holomorphic, not holomorphic. This complex comparison is mathematical exposition, not a change of scalars in the real chart declaration above.

Source: Frédéric Paulin, [*Groupes et géométries*, §1.5.5, E.19 and Schème, pp.107, 125–126](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=107). Compare [*Géométrie différentielle élémentaire*, E.49(3), p.46](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=46), which asks for analyticity of both the kernel and image on every fixed-rank stratum. Here the product coordinates make explicit the submersion in the surjective case; the conjugate transpose is essential in the Hermitian case.
