# Sono-Leontief separability theorem

A smooth function depends on a group of variables only through a group aggregator exactly when marginal rates of substitution within the group do not depend on variables outside it. This is the calculus test for weak separability.

**Setting.** Let $U=X_I\times X_J$ with $X_I\subseteq\mathbb{R}^{|I|}$ and $X_J\subseteq\mathbb{R}^{|J|}$ open and connected, $|I|\ge 2$, and let $f:U\to\mathbb{R}$ be continuously differentiable with $\partial f/\partial x_i>0$ on $U$ for every $i\in I$.

**Theorem (Leontief 1947; Sono 1961).** Consider

- (a) for all $i,j\in I$ and $k\in J$, on $U$,

    $$
    \frac{\partial}{\partial x_k}\left(\frac{\partial f/\partial x_i}{\partial f/\partial x_j}\right)=0;
    $$

- (b) there are $g:X_I\to\mathbb{R}$ and $F$, strictly increasing in its first argument, with $f(x_I,x_J)=F(g(x_I),x_J)$ on $U$.

Then (b) implies (a) whenever $g$ is differentiable. Conversely, (a) implies (b) on every neighborhood of the form $V_I\times X_J$ on which the level sets of $x_I\mapsto f(x_I,\bar x_J)$ are connected for some fixed $\bar x_J$; in particular (a) implies (b) locally around every point.

## Expansion

- (b) to (a): the chain rule gives $f_i/f_j=g_i/g_j$, which does not involve $x_J$.
- (a) to (b): take $g(x_I)=f(x_I,\bar x_J)$; condition (a) makes $\nabla_If(\cdot,x_J)$ a positive multiple of $\nabla g$ for every $x_J$.
- Along any $C^1$ path inside a connected level set of $g$, $f(\cdot,x_J)$ therefore has zero derivative, so $f$ is constant on level sets of $g$ and $F(t,x_J)$ is well defined and increasing in $t$.

## Depends on

- [Weak and strong separability](weak-separability.md)

## Proof depends on

None.

## Sources

- Leontief (1947), Introduction to a theory of the internal structure of functional relationships, Econometrica 15(4), 361-373: [doi:10.2307/1905335](https://doi.org/10.2307/1905335)
- Sono (1961), The effect of price changes on the demand and supply of separable goods, International Economic Review 2(3), 239-271 (cited from the original journal).
