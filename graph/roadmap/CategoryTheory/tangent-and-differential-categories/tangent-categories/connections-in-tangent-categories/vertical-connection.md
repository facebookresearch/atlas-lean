# Vertical connections

Let $(\mathcal X,\mathbb T)$ be a tangent category and let $\mathsf q=(q:E\to M,+_q,0_q,\lambda)$
be a [differential bundle](differential-bundle.md). A **vertical descent** on $\mathsf q$ is a
morphism $K:TE\to E$ that is a retraction of the lift, $K\circ\lambda=1_E$. A **vertical
connection** on $\mathsf q$ is a vertical descent $K$ such that

- $(K,p_M)$ is a linear bundle morphism from $T(\mathsf q)$ to $\mathsf q$, and
- $(K,q)$ is a linear bundle morphism from the tangent bundle $(p_E,+_E,0_E,\ell_E)$ of $E$ to
  $\mathsf q$.

Equivalently, $K:TE\to E$ is a vertical connection if and only if

$$
K\circ\lambda=1_E,\qquad q\circ K=q\circ p_E,\qquad
\lambda\circ K=T(K)\circ\ell_E,\qquad \lambda\circ K=T(K)\circ c_E\circ T(\lambda).
$$

A vertical connection is **affine** when $\mathsf q$ is the tangent bundle
$(p_M,+_M,0_M,\ell_M)$ of $M$, so that $K:T^2M\to TM$.

In the tangent category of smooth manifolds, an affine vertical connection on $\mathbb R^n$ has
the form $K(w,v,y,x)=(w+\psi(x)\cdot v\cdot y,\,x)$ on
$T^2\mathbb R^n=\mathbb R^{4n}$, where $\psi(x)$ is the bilinear map whose coefficients are the
Christoffel symbols $\Gamma^i_{jk}(x)$ of the connection.

## Depends on

- [Differential bundles](differential-bundle.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Connections in tangent categories*, Theory and
  Applications of Categories 32 (2017), no. 26, 835–888: Definition 3.2 (vertical descents,
  vertical connections, affine connections), Lemma 3.3 (the four equations) and Example 3.6(1)
  (the Euclidean case).
  [TAC](http://www.tac.mta.ca/tac/volumes/32/26/32-26abs.html).
