# Linear-time initialization for two-dimensional linear programming

Let $H$ be a finite set of closed half-planes in $\mathbb{R}^2$, in coordinates where the nonzero objective is $c=(0,1)$, and let

$$
K(p)=K_{(0,1)}(p)=(p_y,-p_x,-p_y).
$$

For each $h\in H$, let $\eta(h)$ be its inward normal, the negative of the outward normal in the definition of a closed half-plane, and let $\ell_h$ be its boundary line. A direction $d$ belongs to the recession cone of $h$ exactly when $\eta(h)\mathbin{\cdot}d\ge 0$. For $d_y>0$, define

$$
H^0(d)=\{h\in H:\eta(h)\mathbin{\cdot}d=0\}.
$$

An objective-increasing feasible ray $p+t d\subseteq\bigcap H$ for $t\ge 0$ and $d_y>0$ exists if and only if there is a direction $d$ with $d_y>0$ and $\eta(h)\mathbin{\cdot}d\ge 0$ for every $h\in H$ such that $\bigcap H^0(d)\ne\varnothing$. A pair of one-dimensional feasibility tests finds such a ray in $O(|H|)$ time when it exists; when the direction test succeeds but the tight half-planes $H^0(d)$ are infeasible, two members of $H^0(d)$ have empty intersection and certify that $H$ is infeasible.

If the direction test is infeasible, it either gives two half-planes $h_1,h_2\in H$ for which $\{h_1,h_2\}$ has the unique $K$-maximizer $\ell_{h_1}\cap\ell_{h_2}$, or gives one exceptional half-plane $h_1$ whose inward normal $\eta(h_1)$ is a positive multiple of $(0,-1)$. In the exceptional case, a scan for a half-plane $h_2$ with positive horizontal component $\eta_x(h_2)>0$ either supplies the second half-plane and the same unique-maximizer conclusion, or leaves a one-dimensional program formed by the half-planes with $\eta_x(h)=0$. That program either returns two certificate half-planes from $H$ whose intersection is empty, or returns a point $p$ such that $p+t(-1,0)$ for $t\ge 0$ is a feasible ray all of whose points maximize $p_y$ over $\bigcap H$. Thus this initialization takes $O(|H|)$ time and returns an objective-increasing feasible ray for the full input, an optimal ray for the full input, two certificate half-planes proving infeasibility, or a pair $h_1,h_2$ with a unique $K$-maximizer.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)
- [Recession cone](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/recession-cone.md)

## Proof depends on

- [One-dimensional linear programming in linear time](one-dimensional-linear-programming-in-linear-time.md)

## Sources

- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008, §4.5: Lemma 4.9 and its proof, p. 80 (the direction-and-tight-set criterion and construction of a full-input objective-increasing ray); pp. 80–81 (the two one-dimensional tests, boundedness certificates, exceptional inward-normal branch, horizontal one-dimensional program, and full-input optimal ray).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, [companion pseudocode collection](https://ics-websites.science.uu.nl/geobook/pseudo.pdf) for *Computational Geometry: Algorithms and Applications*, 3rd ed., “2D Randomized LP,” p. 16, steps 1–7 (the direction test, tight-set test, ray and infeasibility outputs, and bounded starting pair).
