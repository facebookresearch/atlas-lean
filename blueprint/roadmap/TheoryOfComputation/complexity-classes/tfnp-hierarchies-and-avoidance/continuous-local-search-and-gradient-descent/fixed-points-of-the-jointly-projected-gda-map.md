# Fixed points of the jointly projected GDA map

This page looks at the projected gradient descent-ascent update on a polytope when the step is projected jointly onto the feasible set. It asks whether this update has fixed points and how they relate to the update that projects onto coordinate slices.

Let $K\subseteq[0,1]^{d_1}\times[0,1]^{d_2}$ be a nonempty polytope given by linear constraints $g(x,y)\le0$. Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz), so its gradient is continuous. Write $\Pi_C$ for Euclidean projection onto a nonempty closed convex set $C$. Write $K(y)=\{x:(x,y)\in K\}$ and $K(x)=\{y:(x,y)\in K\}$ for the slices of $K$. The coordinate-slice map $(x,y)\mapsto\bigl(\Pi_{K(y)}(x-\nabla_xf(x,y)),\,\Pi_{K(x)}(y+\nabla_yf(x,y))\bigr)$ need not map $K$ into itself. For example, for $K=\{(x,y)\in[0,1]^2:x+y\le1\}$ and $f=-x+y$ it sends $(0,0)$ to $(1,1)\notin K$.

**Lemma.** The joint map
$$
F(x,y)=\Pi_K\bigl(x-\nabla_xf(x,y),\ y+\nabla_yf(x,y)\bigr)
$$
is a continuous self-map of $K$, so it has fixed points by Brouwer; every fixed point of $F$ satisfies the coordinate-slice conditions $x=\Pi_{K(y)}(x-\nabla_xf(x,y))$ and $y=\Pi_{K(x)}(y+\nabla_yf(x,y))$.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623. Introduction, Local Regime paragraph (Brouwer's fixed point theorem applied to the projected gradient descent-ascent map); definition of $F_{sGDA}$.
