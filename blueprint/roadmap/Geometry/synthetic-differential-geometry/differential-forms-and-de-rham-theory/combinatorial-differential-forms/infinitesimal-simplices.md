# The infinitesimal simplicial and cubical complexes of a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Let $M$ be a manifold. An **infinitesimal $k$-whisker** at $x_0$ is a $(k+1)$-tuple
$(x_0,x_1,\dots,x_k)$ of points of $M$ with $x_0\sim x_i$ for $i=1,\dots,k$; an **infinitesimal
$k$-simplex** is a $(k+1)$-tuple of mutual neighbours, $x_i\sim x_j$ for all $i,j$. The whiskers form a
bundle $\mathrm{Wh}_k(M)\to M$, $(x_0,\dots,x_k)\mapsto x_0$, with the sub-bundle $M_{\langle k\rangle}$
of infinitesimal $k$-simplices; $M_{\langle1\rangle}=M_{(1)}$. The symmetric group $S_k$ acts fibrewise
on $\mathrm{Wh}_k(M)$ by permuting $x_1,\dots,x_k$, and $S_{k+1}$ acts on $M_{\langle k\rangle}$ by
permuting all vertices. If $M$ is open in a finite-dimensional vector space $V$,
$\mathrm{Wh}_k(M)\cong M\times D(V)^k$ and $M_{\langle k\rangle}\cong M\times\tilde D(k,V)$ over $M$, via
$(x_0,\dots,x_k)\mapsto(x_0,(x_1-x_0,\dots,x_k-x_0))$.

As $k$ ranges, the $M_{\langle k\rangle}$ form a symmetric simplicial set $M_{\langle\bullet\rangle}$:
the face $\partial_i$ omits $x_i$ and the degeneracy $s_j$ repeats $x_j$. The sets $M_{[k]}$ of
infinitesimal $k$-dimensional parallelepipeda form a cubical subcomplex $M_{[\bullet]}$ of the
cubical complex $S_{[\bullet]}(M)$ of **singular cubes** $g:R^k\to M$, whose faces are
$\partial^a_i g=g\circ\delta^a_i$ for $a\in\{0,1\}$, with
$\delta^a_i(t_1,\dots,t_{k-1})=(t_1,\dots,t_{i-1},a,t_i,\dots,t_{k-1})$; on parallelepipeda,
$\partial^0_i[x_0,\dots,x_k]=[x_0,\dots,\widehat{x_i},\dots,x_k]$ and
$\partial^1_i[x_0,\dots,x_k]=[x_i,x_1-x_0+x_i,\dots,\widehat{x_i},\dots,x_k-x_0+x_i]$. An
infinitesimal simplex is **degenerate** if two of its vertices are equal; a parallelepipedum
$[x_0,\dots,x_k]$ is degenerate if $x_i=x_0$ for some $i\neq0$.

## Depends on

- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, "Infinitesimal simplices and whiskers", (2.1.5), and "The infinitesimal
  (simplicial and cubical) complexes"; §2.8, (2.8.1)–(2.8.2) and the notions of degeneracy;
  §9.8, the faces of singular cubes. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
