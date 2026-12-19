# The specialization criterion for polydegree stratum inclusion

Let $d\ge2$ and $e\ge1$ be integers, and view the [coefficient polynomials and determinant](polydegree-ideal-condition.md) $g_{n,e}$ and $a_{d,e}$ in $\mathbb C[x_1,\ldots,x_e]$. Let $G$ be the group of complex plane polynomial automorphisms. The stratum $G_{(b_1,\ldots,b_k)}$ consists of the automorphisms whose nonaffine triangular factors in a reduced Jung–van der Kulk factorization have degrees $b_1,\ldots,b_k$ in that order. Here the triangular subgroup consists of maps $(X,Y)\mapsto(uX+P(Y),vY+w)$ with $u,v\in\mathbb C^\times$, $w\in\mathbb C$ and $P\in\mathbb C[Y]$. Closures are taken in the Zariski ind-topology on $G$, defined using the coefficient topology on each bounded-degree stage.

**Theorem 4 (Lewis–Perry–Straub).** Suppose there is an evaluation homomorphism $\psi:\mathbb C[x_1,\ldots,x_e]\to\mathbb C$ such that

- $\psi(g_{d+i,e})=0$ for every integer $0\le i\le e-2$;
- $\psi(g_{d+e-1,e})\ne0$;
- $\psi(a_{d,e})\ne0$.

Then

$$
G_{(d+e)}\subseteq\overline{G_{(d,e+1)}}.
$$

## Depends on

- [The polydegree ideal condition](polydegree-ideal-condition.md) defines the polynomials evaluated by $\psi$.
- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md) supplies the group construction underlying the reduced factorization recalled in §1.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) gives the meaning of the bar in the ind-topology on $G$.

## Sources

- Drew Lewis, Kaitlyn Perry and Armin Straub, [*An algorithmic approach to the Polydegree Conjecture for plane polynomial automorphisms*](https://doi.org/10.1016/j.jpaa.2019.04.002), *J. Pure Appl. Algebra* **223** (2019), no. 12, 5346–5359. [arXiv:1809.09681v1](https://arxiv.org/pdf/1809.09681v1), §1, pp. 1–2 for the strata and closure; §1.2, p. 3, Theorem 4 for the specialization criterion.
