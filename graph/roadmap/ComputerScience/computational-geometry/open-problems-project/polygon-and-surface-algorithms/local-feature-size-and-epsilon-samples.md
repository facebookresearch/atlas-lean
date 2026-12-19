# Local feature size and ε-samples of a surface

**Smooth closed surfaces.** A *surface* $S \subset \mathbb{R}^3$ is a 2-manifold embedded in $\mathbb{R}^3$. It is *smooth* if every point $p \in S$ has a neighborhood $W \subseteq \mathbb{R}^3$ and a map $\pi : U \to W \cap S$ from an open set $U \subseteq \mathbb{R}^2$ onto $W \cap S$ such that $\pi$ is differentiable, $\pi$ is a [homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md) onto $W \cap S$, and the differential $d\pi_q$ is one-to-one at every $q \in U$. A smooth surface is *closed* if it is [compact](../../../../Topology/topological-spaces/compact-space.md) and has no boundary.

**Medial axis and local feature size.** Let $\Sigma \subseteq \mathbb{R}^3$ be a nonempty set and write $d$ for the Euclidean distance. The *medial axis* $M$ of $\Sigma$ is the closure of the set of points of $\mathbb{R}^3$ that have more than one closest point in $\Sigma$. When $M$ is nonempty, the *local feature size* of $\Sigma$ is the function $f : \Sigma \to \mathbb{R}$ with

$$f(x) = d(x, M) = \inf_{m \in M} d(x, m),$$

the distance from $x$ to the medial axis.

**Samples.** A *sample* of $\Sigma$ is a finite set $P \subseteq \Sigma$. For $\varepsilon > 0$, a sample $P$ is an *$\varepsilon$-sample* of $\Sigma$ if every $x \in \Sigma$ has a sample point $p \in P$ with

$$d(p, x) \le \varepsilon f(x).$$

If $\Sigma$ is a surface and $f(x_0) = 0$ for some $x_0 \in \Sigma$, then $\Sigma$ has no $\varepsilon$-sample with $\varepsilon < 1$: since $f(x) \le d(x, x_0)$ (Amenta and Bern, Lemma 1 of the authors' version), every point $x \ne x_0$ of $\Sigma$ needs a sample point $p \ne x_0$ with $d(p, x_0) \le 2 d(x, x_0)$, and since such points $x$ come arbitrarily close to $x_0$, a finite set cannot supply them all. The theorems that use this page therefore concern surfaces with positive local feature size.

## Remarks

The source's claims beyond the statement above. Amenta and Bern: "Since LFS(p) is at most the radius of the smaller medial ball, W is also confined between the two tangent balls of radius LFS(p). We call these the tangent balls at p; we shall use the tangent balls to bound the curvature of W in terms of LFS(p)." (Section 5, p. 487.) Amenta and Bern write $W$ for the surface and LFS for $f$.

## Depends on

- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

None.

## Sources

- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: the glossary entries "Sample", "Medial axis" (p. 915), "Local feature size" and "ε-sample" (p. 916), the glossary entries "Surface", "Smooth Surface" and "Smooth Closed Surface" (p. 921).
- N. Amenta and M. Bern, "Surface reconstruction by Voronoi filtering", *Discrete & Computational Geometry* 22 (1999), 481–504, <https://doi.org/10.1007/PL00009475>: Definitions 1–3 (medial axis, local feature size and $r$-sample), pp. 485–486, and Section 5, p. 487; Lemma 1 in the authors' version dated August 25, 1998, <http://www.cs.ucdavis.edu/~amenta/pubs/crustTheory.pdf>, p. 7.
