# Joint and slice GDA fixed points are equivalent

This page compares two search problems for projected gradient descent-ascent on a polytope. One finds approximate fixed points of the update projected jointly onto the feasible set. The other finds approximate fixed points of the update projected onto coordinate slices.

Let $K\subseteq[0,1]^{d_1}\times[0,1]^{d_2}$ be a nonempty polytope given by linear constraints $g(x,y)\le0$. Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz). Write $\Pi_C$ for Euclidean projection onto a nonempty closed convex set $C$, and $\|\cdot\|$ for the Euclidean norm. Write $K(y)=\{x:(x,y)\in K\}$ and $K(x)=\{y:(x,y)\in K\}$ for the slices of $K$.

The two maps are the coordinate-slice map $F_{GDA}(x,y)=\bigl(\Pi_{K(y)}(x-\nabla_xf(x,y)),\,\Pi_{K(x)}(y+\nabla_yf(x,y))\bigr)$ and the joint map $F(x,y)=\Pi_K\bigl(x-\nabla_xf(x,y),\ y+\nabla_yf(x,y)\bigr)$. For a map $M$ and $\alpha>0$, a point $z\in K$ is an $\alpha$-approximate fixed point of $M$ if $\|z-M(z)\|<\alpha$. Computing approximate fixed points of a map is the search problem that takes $f$, $K$ and $\alpha$ as input and asks for an $\alpha$-approximate fixed point. Two search problems are computationally equivalent if there are polynomial-time reductions from each one to the other.

**Theorem.** Computing approximate fixed points of the two maps is computationally equivalent: there are polynomial-time reductions from computing approximate fixed points of $F$ to computing approximate fixed points of $F_{GDA}$, and back.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623. Section sec:existence, proof of Theorem t:PPAD_inclusion.
