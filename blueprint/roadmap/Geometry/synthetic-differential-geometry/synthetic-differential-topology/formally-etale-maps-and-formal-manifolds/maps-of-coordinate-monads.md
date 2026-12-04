# Maps of coordinate monads preserve their order

Let $\mathcal E$ be cartesian closed with finite limits and let $R$ be a
commutative ring object satisfying Axiom $1''$. Fix $r,n,m\geq0$, a parameter
object $T$ and $x:T\to R^n$. For every map
$f:\mathfrak M_r(x)\to R^m$, put $y(t)=f(t,x(t))$. Then $(p_T,f)$ factors
uniquely through the target monad:

$$
\mathfrak M_r(x)\longrightarrow\mathfrak M_r(y)
\rightarrowtail T\times R^m.
$$

Here $\mathfrak M_r(x)$ is the family of coordinate $r$-monads over $T$;
$(t,x(t))$ is its base section. In particular, every map $F:R^n\to R^m$
satisfies $x\sim_r z\Rightarrow F(x)\sim_r F(z)$ at every parameter object.
The map is arbitrary, not required to be linear, and no inverse of $2$ is
assumed. Use $D_r(0)=R^0=1$ for dimension zero.

## Proof sketch

Translate the source monad by $x(t)$ to $T\times D_r(n)$. The map
$g(t,d)=f(t,x(t)+d)-f(t,x(t))$ has zero basepoint, so its values lie in
$D_r(m)$ by Corollary I.6.2. Translate back in the target.

## Depends on

- [Coordinate neighbour relations](coordinate-neighbour-relation.md)
- [Monads of a specified neighbour relation](neighbour-monad.md)
- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)

## Proof depends on

- [Basepoint-zero maps preserve finite-order infinitesimals](basepoint-zero-maps-preserve-infinitesimals.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Corollary I.6.5, its dependence on
  Corollary I.6.2, and the monad fibre description (6.7). This page states the
  finite-order part, uniformly in parameters; it does not require an infinite
  union of infinitesimal loci.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
