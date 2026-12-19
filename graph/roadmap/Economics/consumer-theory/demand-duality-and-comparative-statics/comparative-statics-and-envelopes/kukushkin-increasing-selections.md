# Kukushkin increasing selections theorem

A correspondence from a chain that increases in a weak two-sided sense and has chain-complete values admits an increasing selection. Monotone comparative statics of argmax sets therefore yield monotone optimal policies without lattice structure on the values.

**Setting.** Let $T$ be a chain and $X$ a poset. Let $F:T\to 2^X$ have nonempty values that are chain-complete: every nonempty chain $C\subseteq F(t)$ has a supremum and an infimum in $X$, and both belong to $F(t)$. Assume $F$ is weakly increasing: for $t<t'$, every $x\in F(t)$ has some $y\in F(t')$ with $y\ge x$, and every $x'\in F(t')$ has some $z\in F(t)$ with $z\le x'$.

**Finite-chain version.** If $T$ is finite, there is a selection $\xi:T\to X$ with $\xi(t)\in F(t)$ for all $t$ and

$$
t<t'\implies \xi(t)\le\xi(t').
$$

## Expansion

- Order partial increasing selections defined on subsets of $T$ by extension and apply Zorn's lemma to obtain a maximal one.
- Chain-completeness lets one pass to limits: at a point $t$ outside the domain, the suprema of values below $t$ and infima of values above $t$ give admissible bounds.
- The two-sided weak monotonicity provides an element of $F(t)$ between these bounds, contradicting maximality unless the domain is all of $T$.

## Depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)

## Proof depends on

None.

## Sources

- [Kukushkin (2013), Increasing Selections from Increasing Multifunctions, Order 30, 541–555](https://doi.org/10.1007/s11083-012-9260-6)
