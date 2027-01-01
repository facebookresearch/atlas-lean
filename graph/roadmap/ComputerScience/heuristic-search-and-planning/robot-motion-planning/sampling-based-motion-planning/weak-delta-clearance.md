# Weak clearance of a collision-free path

Let $d\ge 2$ be an integer and $F$ the Euclidean closure of an open subset of $(0,1)^d$. Write $\mathcal P_F$ for the space of continuous finite-total-variation maps $[0,1]\to\mathbb R^d$ with image in $F$. For any continuous finite-total-variation map $u:[0,1]\to\mathbb R^d$, set $\|u\|_{\mathrm{BV}}=\int_0^1\|u(t)\|_2\,dt+\operatorname{TV}(u)$, where $\operatorname{TV}$ is the total variation for the Euclidean norm. Use the metric $\|\sigma-\tau\|_{\mathrm{BV}}$ on $\mathcal P_F$, with subtraction taken pointwise. A path in $\mathcal P_F$ has strong $r$-clearance, for $r>0$, if the closed Euclidean ball of radius $r$ centered at each point of the path, including both endpoints, is contained in $F$. For $\delta>0$, a path $\sigma\in\mathcal P_F$ has weak $\delta$-clearance if there is a continuous map $H:[0,1]\to\mathcal P_F$ such that $H(0)=\sigma$, $H(1)$ has strong $\delta$-clearance, and $H(a)(0)=\sigma(0)$ and $H(a)(1)=\sigma(1)$ for every $a\in[0,1]$. In addition, for each $a\in(0,1]$ there must be an $r_a>0$ for which $H(a)$ has strong $r_a$-clearance.

## Depends on

- [Is BVPath](../robust-feasibility/is-bvpath.md)

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, "Sampling-based Algorithms for Optimal Motion Planning", The International Journal of Robotics Research (2011), author manuscript at https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf, Sections 4.1–4.2, strong and weak clearance and the bounded-variation norm, manuscript pp. 16–17 and 21–22.
