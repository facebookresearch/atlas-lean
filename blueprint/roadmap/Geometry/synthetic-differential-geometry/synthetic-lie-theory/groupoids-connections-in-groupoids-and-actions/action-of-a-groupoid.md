# Actions of groupoids on bundles

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $\Phi\rightrightarrows M$ a groupoid. A **right
action** on $p:E\to M$ assigns $a\triangleleft g\in E_y$ to $a\in E_x$,
$g:x\to y$, with
$$
a\triangleleft\mathrm{id}_x=a,\qquad
(a\triangleleft g)\triangleleft h=a\triangleleft(gh).
$$
Equivalently it is a functor over $M$ to $S(E\to M)$; a linear action on a
vector bundle factors through $GL(E\to M)$.

An order-$l$ natural structure is an action by $\Pi^{(l)}(M)$. It induces an
order-$(k+l)$ structure on $J^kE$. If $f:x\to y$ is an invertible
$(k+l)$-jet and $\sigma$ a section $k$-jet at $x$, define
$$
(\sigma\triangleleft f)(y')
=\sigma(x')\triangleleft\bigl(f|_{M_l(x')}\bigr),
\qquad x'=f^{-1}(y'),\quad y'\sim_k y.
$$
The order-addition law ensures that the indicated restriction exists.
The resulting action obeys identities and composition by restriction and
the original action laws.

## Depends on

- [Groupoids over a manifold](groupoid.md)
- [The jet bundle J^k E](../../jets-and-differential-operators/jets-and-jet-bundles/jet-bundle-of-a-bundle.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §5.3, action laws, natural structures and Proposition 5.3.4.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
