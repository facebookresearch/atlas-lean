# Pressure, energy and uniqueness for Sobolev-smooth Euler solutions

Let $\|\cdot\|$ be the norm of $L^2(\mathbb R^3;\mathbb R^3)$, and let $\mathbb P$ be the orthogonal projection of this space onto the closed subspace of the fields with weak divergence $0$. Let $(v,p)$ be an [all-orders Sobolev solution of the Euler equations](local-euler-sobolev-class.md) on an interval $I$, with the path $w$ of its definition. Then:

1. $w=-\mathbb P(D_xv\,v)$ and $\nabla_xp=-(D_xv\,v-\mathbb P(D_xv\,v))$ at all interior times $t$ of $I$. So $v$ determines $w$ and $\nabla_xp$ at these times, and it determines $p(\cdot,t)$ up to a constant that depends on $t$.
2. $\|v(\cdot,t)\|=\|v(\cdot,0)\|$ for all $t\in I$.
3. If $(v_1,p_1)$ and $(v_2,p_2)$ are two such solutions on $I$, then for all $t\in I$

$$
\|v_1(\cdot,t)-v_2(\cdot,t)\|\le\|v_1(\cdot,0)-v_2(\cdot,0)\|\,\exp\Bigl|\int_0^t\sup_x\|D_xv_2(x,s)\|\,ds\Bigr| .
$$

In particular the initial value determines $v$ on $I$, and at every interior time $t$ it determines $p(\cdot,t)$ up to a constant that depends on $t$.

## Depends on

- [All-orders Sobolev Euler solutions on a time interval](local-euler-sobolev-class.md)

## Proof depends on

- [Paths of functions with square integrable derivatives of all orders](sobolev-smooth-path.md), assertions 1 and 2
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion adds a page for the orthogonality of gradients and fields without divergence in $L^2(\mathbb R^3)$, and compares the solution with less regular ones.

## Sources

- The statement and its proof are derived here.
