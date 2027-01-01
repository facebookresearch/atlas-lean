# Kukushkin increasing selections theorem

A correspondence from a finite chain that increases in a weak two-sided sense and has chain-complete values admits an increasing selection. On a finite chain, monotone comparative statics of argmax sets therefore yield monotone optimal policies without lattice structure on the values.

**Setting.** Let $T$ be a chain and $X$ a poset. Let $F:T\to 2^X$ have nonempty values that are chain-complete: every nonempty chain $C\subseteq F(t)$ has a supremum and an infimum in $X$, and both belong to $F(t)$. Assume $F$ is weakly increasing: for $t<t'$, every $x\in F(t)$ has some $y\in F(t')$ with $y\ge x$, and every $x'\in F(t')$ has some $z\in F(t)$ with $z\le x'$.

**Finite-chain version.** If $T$ is finite, there is a selection $\xi:T\to X$ with $\xi(t)\in F(t)$ for all $t$ and

$$
t<t'\implies \xi(t)\le\xi(t').
$$

## Expansion

- If $T$ is empty, take the empty selection. Otherwise list $T$ as $t_1<\dots<t_N$ and choose any $\xi(t_1)\in F(t_1)$.
- Given $\xi(t_k)\in F(t_k)$, weak monotonicity gives $\xi(t_{k+1})\in F(t_{k+1})$ with $\xi(t_{k+1})\ge\xi(t_k)$; continue upward to $t_N$.
- Extending an arbitrary partial selection, as a Zorn argument would, can fail: values prescribed on both sides of a point need not leave room there. For $F(t_1)=\{0,1\}$, $F(t_2)=\{0,2\}$ and $F(t_3)=\{1,2\}$, which is weakly increasing with chain-complete values, the choice $\xi(t_1)=\xi(t_3)=1$ has no increasing extension to $t_2$. Chain-completeness is a condition within each value, not across times.

## Depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)

## Proof depends on

None.

## Sources

- [Kukushkin (2013), Increasing Selections from Increasing Multifunctions, Order 30, 541–555](https://doi.org/10.1007/s11083-012-9260-6)
