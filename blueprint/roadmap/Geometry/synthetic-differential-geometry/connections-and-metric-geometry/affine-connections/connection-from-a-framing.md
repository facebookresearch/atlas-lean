# Framings give flat connections

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $V$ be finite-free. A **$V$-framing** of $M$ is an isomorphism
$k:M\times D(V)\to M_{(1)}$ over the first projection to $M$, with
$k_x(0)=x$. Write $k_x:D(V)\to M_1(x)$ for its fibre map. Then

$$
\lambda_k(x,y,z)=k_y(k_x^{-1}(z))
$$

defines a flat affine connection on $M$.

The framing form $\omega(x,y)=k_x^{-1}(y)\in V$ is closed, meaning
$\omega(x,y)+\omega(y,z)=\omega(x,z)$ on every infinitesimal 2-simplex,
if and only if $\lambda_k$ is torsion free. Equivalently, on every such
simplex $\lambda_k(x,y,z)=y-x+z$, using the canonical affine combination.

If $f:M\to V$ satisfies $\omega(x,y)=f(y)-f(x)$ for every $x\sim y$, then
$f$ maps $M_1(x)$ bijectively onto $M_1(f(x))$ and

$$
f(\lambda_k(x,y,z))=f(y)-f(x)+f(z).
$$

Thus a primitive of the framing form witnesses infinitesimal integrability
of the connection. The first-monad bijection here is the source's étale
condition; no unassumed inverse function theorem or global injectivity of
$f$ is claimed.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [Torsion-free connections are symmetric](torsion-free-connection.md) — `af_bfe2d6cc4dbc45d6e755942c`
- [Flatness and curvature of an affine connection](curvature-of-an-affine-connection.md) — `af_dfbd0ff620430fd9326bc5ba`
- [Simplicial, whisker and cubical differential forms](../../differential-forms-and-de-rham-theory/combinatorial-differential-forms/simplicial-differential-form.md) — `af_58128bcf9b0b41caff44782a`
- [The coboundary of combinatorial forms](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/coboundary-of-a-form.md) — `af_5c1f4937f0c2143491a53f03`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.2, the framing definition; §2.4, Proposition 2.4.1, Theorem 2.4.2,
  Definitions 2.4.4–2.4.5 and Proposition 2.4.6. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
