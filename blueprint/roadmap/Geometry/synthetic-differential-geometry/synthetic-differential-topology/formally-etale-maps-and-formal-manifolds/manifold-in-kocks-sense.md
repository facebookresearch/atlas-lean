# Manifolds and their neighbour relations

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$. An **étaleness notion** (in the sense of Joyal) is a class
$\mathcal R$ of maps of $\mathcal E$ that (i) contains the isomorphisms and is closed under
composition; (ii) is stable under pullback; (iii) descends along epimorphisms: in a pullback of $u$
along an epimorphism $g$, if the pulled-back map is in $\mathcal R$ then so is $u$; (iv) contains
both factors of the epi–mono factorization of each of its maps; (v) contains $g$ whenever
$g\circ p\in\mathcal R$, $p\in\mathcal R$ and $p$ is epic; (vi) contains the coproduct injections,
and contains $f:\sum A_i\to B$ whenever it contains every $f\circ\mathrm{incl}_i$; and (vii) contains
the diagonal $A\to A\times_BA$ of each of its maps $A\to B$. Its monic members are the **open
inclusions**. Fix an étaleness notion $\mathcal R$ contained in the class of formally étale maps
and for which $\mathrm{Inv}(R)\subseteq R$ is open. Then every open $U\subseteq R^n$ is formally
open: $x\in U$ and $y\sim_kx$ imply $y\in U$.

An **$n$-dimensional manifold** is an object $M$ admitting an external family $\{U_i\}_{i\in I}$ of
objects with open inclusions $U_i\to M$, jointly surjective, and open inclusions $U_i\to R^n$ (an
**atlas**; the $U_i\to M$ are **coordinate charts**). For $x,y$ in $M$, $x\sim_ky$ if there are a
coordinate chart $f:N\to M$ with $N\subseteq R^n$ open and $x'\sim_ky'$ in $N$ with $f(x')=x$ and
$f(y')=y$. The relation $\sim_k$ is reflexive and symmetric; an open subspace $N\subseteq M$ is
stable under $\sim_k$ and its inclusion preserves and reflects $\sim_k$; every map between manifolds
preserves $\sim_k$. The **$k$th neighbourhood of the diagonal** is
$M_{(k)}=\{(x,y)\in M\times M\mid x\sim_ky\}$, and the **$k$-monad** around $x$ is
$\mathfrak M_k(x)=\{y\in M\mid x\sim_ky\}$, with $\mathfrak M(x)=\mathfrak M_1(x)$. If $M$ is an open
subset of an $n$-dimensional vector space $V$, then $(x,y)\mapsto(x,y-x)$ is an isomorphism
$M_{(k)}\cong M\times D_k(V)$ over $M$.

## Depends on

- [Formally étale maps](formally-etale-map.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, the definition of manifolds, atlases and coordinate charts, the neighbour
  relations $\sim_k$ and their properties, $M_{(k)}$, (2.1.1) and the monads; §9.6, the properties
  (i)–(iv) of étaleness notions. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.19, the stability properties (i)–(vii) of Joyal's abstract étaleness notions.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
