# Gabszewicz-Mertens core equivalence with small atoms

Gabszewicz and Mertens proved that core equivalence survives the presence of large traders as long as the atoms are not too big relative to the atomless sector, so each atom could be replicated by small traders of its own type.

**Setting.** Use the mixed market with atoms of the companion definition, with atoms $A_1,A_2,\dots$ and atomless part $T_0$. Assume every preference is the strict part of a complete, transitive, continuous, convex and strongly monotone preference on $\mathbb{R}^{\ell}_{+}$ and $\omega(t)\gg 0$ for almost every $t$.

**Smallness condition.** There are pairwise disjoint sets $T_{k}\subseteq T_0$ of small traders such that every $t\in T_k$ has the same preference and endowment density as $A_k$, and

$$
\mu(A_k)<\mu(T_k)\quad\text{for every atom}\ A_k .
$$

**Theorem (Gabszewicz and Mertens 1971).** Under the smallness condition the core equals the set of competitive allocations.

Without such a bound core equivalence can fail, as with a single atom whose small traders of its type are too few.

## Depends on

[Mixed market with atoms](mixed-market-with-atoms.md)

## Proof depends on

None.

## Expansion

- Show that in a core allocation each atom receives what its small replicas receive, since otherwise a coalition using a sub-population of $T_k$ of measure $\mu(A_k)$ imitates the atom and blocks.
- The strict inequality leaves enough replicas to form such imitating coalitions together with other ocean traders.
- Split each atom into an atomless copy of its type and apply atomless core equivalence, then transfer the supporting price back to the atoms by convexity.

## Sources

- [Gabszewicz and Mertens (1971), An Equivalence Theorem for the Core of an Economy Whose Atoms Are Not Too Big, Econometrica 39, 713-721](https://doi.org/10.2307/1909574)
