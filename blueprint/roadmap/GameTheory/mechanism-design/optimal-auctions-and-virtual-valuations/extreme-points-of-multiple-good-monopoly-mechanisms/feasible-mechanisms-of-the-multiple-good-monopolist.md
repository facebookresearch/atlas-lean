# Feasible mechanisms of the multiple-good monopolist

A seller offers $N$ goods to one buyer with additive valuation $x \in I^N = [0, 1]^N$ drawn from a density $f$. A direct mechanism $(p, t)$ gives good $i$ with probability $p_i(x)$ for the transfer $t(x)$; it is incentive compatible and individually rational exactly when the buyer's payoff $u(x) = p(x) \cdot x - t(x)$ is convex with $\nabla u(x) = p(x) \in I^N$ almost everywhere and $u \ge 0$ (Rochet's characterization). The *feasible set* is

$$
W = \{ u \in C^0(I^N) : u \text{ convex}, \ \nabla u(x) \in I^N \text{ a.e.}, \ u(0) = 0 \},
$$

a convex sup-norm compact set, and the seller maximizes the linear functional $\mathbb E_f[\nabla u(x) \cdot x - u(x)]$ over $W$, or equivalently $\langle t, f \rangle$ over the set $T$ of transfers $t = \nabla u \cdot x - u$. A transfer $t$ is *dominated* if some $t' \in T$ has $t' \ge t$ almost everywhere, strictly on a set of positive measure.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alejandro M. Manelli and Daniel R. Vincent, "Multidimensional mechanism design: Revenue maximization and the multiple-good monopoly", Journal of Economic Theory 137 (2007), 153–185, doi:10.1016/j.jet.2006.12.007, Sections 2–3 and 5, Lemma 1, Definitions 2–3 and 5–8 (pp. 157–159, 163–164).
