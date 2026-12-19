# McFadden revenue function duality

For a fixed input bundle, a compact convex output set with free disposal is determined by its revenue function, and revenue functions are characterized by nonnegativity, monotonicity, convexity, linear homogeneity and continuity in output prices.

**Setting.** Fix inputs $x$. Let $P(x)\subseteq\mathbb{R}^m_+$ be nonempty, compact and convex, with output free disposal: $y\in P(x)$ and $0\le y'\le y$ imply $y'\in P(x)$. The revenue function is

$$
R(x,p)=\max\{p\cdot y:y\in P(x)\},\qquad p\in\mathbb{R}^m_+.
$$

**Theorem (McFadden 1978).**

1. $R(x,\cdot)$ is finite, nonnegative, nondecreasing, convex, positively homogeneous of degree one and continuous on $\mathbb{R}^m_+$, and

    $$
    P(x)=\{y\in\mathbb{R}^m_+:p\cdot y\le R(x,p)\ \text{for all}\ p\in\mathbb{R}^m_+\}.
    $$

2. Conversely, every function on $\mathbb{R}^m_+$ with the properties in (1) is the revenue function of exactly one nonempty compact convex output set with output free disposal, namely the set defined by the displayed formula.
3. For $y\in\mathbb{R}^m_+$ the output distance function satisfies $D_o(x,y)=\sup\{p\cdot y/R(x,p):p\ge 0,\ R(x,p)>0\}$ whenever $P(x)\neq\{0\}$.

## Expansion

- Properties in (1) follow because $R(x,\cdot)$ is a maximum of linear functions over a compact subset of the orthant.
- Recovery: a point of the orthant outside $P(x)$ is strictly separated by a normal that free disposal forces to be nonnegative after projection onto the orthant.
- The converse uses monotonicity of the candidate function to show that its support over the orthant-restricted set coincides with it.
- Part (3) follows by applying the recovery formula to $y/\theta$ and optimizing over $\theta$.

## Depends on

- [Shephard input and output distance functions](shephard-distance-functions.md)

## Proof depends on

- [Shephard input and output distance functions](shephard-distance-functions.md)

## Sources

- McFadden (1978), Cost, revenue, and profit functions, in Fuss and McFadden (eds), Production Economics: A Dual Approach to Theory and Applications, North-Holland; review record of the volume in The Scandinavian Journal of Economics (1979): [doi:10.2307/3439500](https://doi.org/10.2307/3439500)
