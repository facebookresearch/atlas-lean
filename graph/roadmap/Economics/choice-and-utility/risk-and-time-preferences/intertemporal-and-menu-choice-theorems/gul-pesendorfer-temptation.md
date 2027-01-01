# Gul–Pesendorfer temptation and self-control representation

Menu preferences satisfying the four axioms below, set betweenness among them, are exactly those represented by a commitment utility plus a temptation utility, minus the cost of resisting the most tempting item; strict preference for smaller menus reveals temptation.

**Setting.** Let $Z$ be a compact metric space and $\Delta(Z)$ the Borel probability measures with the weak topology. Let $\mathcal{A}$ be the nonempty compact subsets of $\Delta(Z)$ with the Hausdorff metric and mixtures $\alpha A+(1-\alpha)B=\{\alpha p+(1-\alpha)q:p\in A,q\in B\}$. Axioms on $\succsim$: weak order; continuity (upper and lower contour sets closed); independence: $A\succ B$ implies $\alpha A+(1-\alpha)C\succ\alpha B+(1-\alpha)C$ for $\alpha\in(0,1]$; set betweenness: $A\succsim B$ implies $A\succsim A\cup B\succsim B$.

**Theorem (Gul and Pesendorfer 2001).** The relation $\succsim$ satisfies the four axioms if and only if there are continuous affine functions $u,v:\Delta(Z)\to\mathbb{R}$ such that

$$
U(A)=\max_{x\in A}\bigl[u(x)+v(x)\bigr]-\max_{y\in A}v(y)
$$

represents $\succsim$.

**Conventions.** Here $u$ is commitment utility and $v$ temptation utility; $U(\{x\})=u(x)$. Strict $A\succ A\cup B$ means $B$ contains a temptation.

## Expansion

- Use independence and continuity to obtain a continuous mixture-linear representation $U$ of $\succsim$ on $\mathcal{A}$.
- Use set betweenness to show $U$ of a menu is determined by its two-element submenus, in the form $U(A)=\max_{x\in A}\min_{y\in A}W(x,y)$.
- Combine linearity with set betweenness to show $W(x,y)=u(x)+v(x)-v(y)$ for affine $u,v$, and verify sufficiency directly.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Gul and Pesendorfer (2001), Temptation and Self-Control, Econometrica](https://doi.org/10.1111/1468-0262.00252)
