# Villas-Boas comparative statics of fixed points

If an upward parameter shift keeps a correspondence pointing weakly above an old fixed point on the upper set of that point, some new fixed point lies above the old one. This order condition does not require the correspondence to be monotone in the state; monotonicity in the state and in the parameter together implies it.

**Setting.** Let $X\subseteq\mathbb{R}^n$ be nonempty, compact and convex, ordered componentwise, and $T$ a poset. For each $t$ let $F(\cdot,t):X\rightrightarrows X$ have nonempty, closed, convex values and a closed graph. Let $t''\ge t'$ and let $x'\in F(x',t')$, and put $K=\{x\in X: x\ge x'\}$.

**Theorem (Villas-Boas 1997).** If $F(x,t'')\cap K\ne\emptyset$ for every $x\in K$, then there is $x''\in F(x'',t'')$ with

$$
x''\ge x'.
$$

The dual statement with lower sets yields a new fixed point below an old one.

## Expansion

- $K$ is nonempty (it contains $x'$), compact and convex.
- $G(x)=F(x,t'')\cap K$ has nonempty, closed, convex values on $K$, and its graph is closed as the intersection of closed sets.
- Kakutani's fixed point theorem gives $x''\in G(x'')$, which is a fixed point of $F(\cdot,t'')$ lying in $K$.
- When $F$ is increasing in $t$ and in $x$ in the strong set order, the hypothesis holds automatically, recovering lattice comparative statics.

## Depends on

- [Milgrom-Roberts comparing equilibria theorem](milgrom-roberts-comparing-equilibria.md)

## Proof depends on

None.

## Sources

- [Villas-Boas (1997), Comparative Statics of Fixed Points, Journal of Economic Theory 73, 183–198](https://doi.org/10.1006/jeth.1996.2224)
