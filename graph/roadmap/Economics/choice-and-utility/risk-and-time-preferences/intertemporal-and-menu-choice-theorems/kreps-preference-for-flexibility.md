# Kreps preference-for-flexibility representation

A ranking of menus that values flexibility is exactly one that evaluates a menu as the sum, over finitely many subjective future states, of the best attainable utility in each state; uncertainty about future tastes explains why bigger menus are better.

**Setting.** Let $Z$ be a finite set of alternatives and $\mathcal{A}$ the set of nonempty subsets of $Z$ (menus). Let $\succsim$ be a weak order on $\mathcal{A}$. Monotonicity: $A\subseteq B$ implies $B\succsim A$. Kreps' axiom: for all $A,B,C\in\mathcal{A}$,

$$
A\sim A\cup B\implies A\cup C\sim A\cup B\cup C.
$$

**Theorem (Kreps 1979).** The weak order $\succsim$ satisfies monotonicity and Kreps' axiom if and only if there are a finite set $S$ and a function $u:Z\times S\to\mathbb{R}$ such that

$$
U(A)=\sum_{s\in S}\max_{x\in A}u(x,s)
$$

represents $\succsim$ on $\mathcal{A}$. The state space and state utilities are not unique.

**Remark.** Necessity is direct: if $U(A)=U(A\cup B)$ then every coordinate maximum over $A\cup B$ equals that over $A$, so adding $C$ to both menus leaves the sums equal.

## Expansion

- Prove necessity coordinatewise as in the remark, and monotonicity from $\max_{A}\le\max_{B}$ when $A\subseteq B$.
- For sufficiency, use the two axioms to show that whether $A\cup B\sim A$ is decided by which alternatives are dominated within $A\cup B$ under a finite family of orderings of $Z$, the subjective states.
- Show the rank of each menu is a strictly increasing function of its vector of state-wise best elements.
- Since $\mathcal{A}$ is finite, choose numerical state utilities whose sum reproduces this increasing aggregator on all menus.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kreps (1979), A Representation Theorem for Preference for Flexibility, Econometrica](https://doi.org/10.2307/1910406)
