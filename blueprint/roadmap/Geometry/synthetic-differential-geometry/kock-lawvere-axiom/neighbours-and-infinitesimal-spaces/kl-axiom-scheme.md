# Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)

Let $R$ be a commutative ring object in a topos in which $2$ is invertible. For a finite-dimensional
vector space $V$ and an $R$-module $W$, a **polynomial map $V\to W$ of degree $\leq k$** is a map
which, in the coordinates of some linear isomorphism $V\cong R^n$, has the form
$x\mapsto\sum_{|\alpha|\leq k}x^\alpha w_\alpha$ with $w_\alpha\in W$. An $R$-module $W$ is a
**Kock–Lawvere (KL) vector space** if:

- (KL for $D_k(V)$ relative to $W$) for every finite-dimensional vector space $V$ and every
  $k\geq1$, every map $D_k(V)\to W$ extends uniquely to a polynomial map $V\to W$ of degree
  $\leq k$; and
- (KL for $\tilde D(m,n)$ relative to $W$) for all $m,n\geq1$, every map $\tilde D(m,n)\to W$ can be
  written uniquely in the form $x\mapsto\sum_S\det(x_S)\,a_S$, where $S$ ranges over the square
  submatrices of $x$, including the empty one, whose determinant is $1$, and $a_S\in W$.

The ring $R$ satisfies the **KL axioms for $D_k(V)$ and $\tilde D(m,n)$** if the $R$-module $R$ is a KL
vector space. For a commutative $k_0$-algebra object $R$, where $k_0$ is a commutative ring with
$\mathbb Q\subseteq k_0$, these axioms are instances of the general Kock–Lawvere axiom: the case of the
Weil algebras whose spectra are the $D_k(n)$ and the $\tilde D(m,n)$. Being a KL vector space is invariant under linear isomorphism; if
$R$ satisfies these axioms, every $R^n$, hence every finite-dimensional vector space, is a KL vector
space. For a KL vector space $W$ and a map $t:D\to W$ there is a unique $w\in W$, the *principal
part* of $t$, with $t(d)=t(0)+d\cdot w$ for all $d\in D$; and if $d\cdot w_1=d\cdot w_2$ for all
$d\in D$ then $w_1=w_2$.

## Depends on

- [Infinitesimal spaces of a finite-dimensional vector space](infinitesimal-spaces-of-a-vector-space.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)
- [The Kock–Lawvere axiom for D_k(n)](../higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)
- [The general Kock–Lawvere axiom](../spectra-of-weil-algebras/general-kock-lawvere-axiom.md)
- [The Weil algebras of the spaces D̃(p, q)](d-tilde-basis.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.3, the general KL axiom scheme for the infinitesimal objects defined by
  Weil algebras and its special cases, the KL axioms for $D_k$, $D_k(n)$ and $\tilde D(m,n)$, the
  definition of KL vector spaces and the consequences that follow it (principal parts and the
  cancellation principle); §9.7 for polynomial maps. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.7 and §I.10, for the vector form of Axiom 1, whose modules the Notes 2006,
  note 5 on Exercise I.5.3, call Euclidean $R$-modules; §I.16, after Theorem 16.4, for Axiom
  $1^W$ for $W(p,q)$ in terms of the basis of minors. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
