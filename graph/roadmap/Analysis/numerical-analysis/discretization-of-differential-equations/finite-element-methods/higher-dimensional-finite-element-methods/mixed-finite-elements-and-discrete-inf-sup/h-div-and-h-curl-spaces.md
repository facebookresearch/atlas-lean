# Hilbert spaces H(div; Ω) and H(curl; Ω)

Mixed and electromagnetic finite-element formulations use the Hilbert spaces $H(\operatorname{div}; \Omega)$ and $H(\operatorname{curl}; \Omega)$ of square-integrable vector fields whose weak divergence or weak curl also lies in $L^2(\Omega)$.

Let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain ($d \ge 2$ for divergence, $d = 3$ for curl). Define

$$
H(\operatorname{div}; \Omega) = \bigl\{ \mathbf{q} \in L^2(\Omega)^d : \operatorname{div} \mathbf{q} \in L^2(\Omega) \bigr\}, \qquad \|\mathbf{q}\|_{H(\operatorname{div}; \Omega)}^2 = \|\mathbf{q}\|_{L^2(\Omega)}^2 + \|\operatorname{div} \mathbf{q}\|_{L^2(\Omega)}^2,
$$

and for $d = 3$, define the weak curl $\operatorname{curl} \mathbf{u} \in L^2(\Omega)^3$ by $\int_\Omega (\operatorname{curl} \mathbf{u}) \cdot \boldsymbol{\varphi}\,dx = \int_\Omega \mathbf{u} \cdot (\operatorname{curl} \boldsymbol{\varphi})\,dx$ for all $\boldsymbol{\varphi} \in C_c^\infty(\Omega; \mathbb{R}^3)$, and set

$$
H(\operatorname{curl}; \Omega) = \bigl\{ \mathbf{u} \in L^2(\Omega)^3 : \operatorname{curl} \mathbf{u} \in L^2(\Omega)^3 \bigr\}, \qquad \|\mathbf{u}\|_{H(\operatorname{curl}; \Omega)}^2 = \|\mathbf{u}\|_{L^2(\Omega)}^2 + \|\operatorname{curl} \mathbf{u}\|_{L^2(\Omega)}^2.
$$

On a conforming simplicial triangulation $\mathcal{T}_h$, integration by parts shows that a piecewise-smooth vector field lies in $H(\operatorname{div}; \Omega)$ (respectively $H(\operatorname{curl}; \Omega)$) precisely when its normal trace $\mathbf{q} \cdot \mathbf{n}_F$ (respectively tangential trace $\mathbf{u} \times \mathbf{n}_F$) is continuous across every interior face $F$.

## Depends on

- [Weak divergence on a set](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
- [Sobolev space $H^1(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Weak divergence on a set](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
- [Sobolev space $H^1(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Sources

- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 2.1.1, Propositions 2.1.1 and 2.1.2, pp. 42–46.
- [P. Monk, *Finite Element Methods for Maxwell's Equations*, Oxford Univ. Press, 2003](https://doi.org/10.1093/acprof:oso/9780198508885.001.0001), Chapter 3, Sections 3.2 and 3.5, pp. 50–60.
