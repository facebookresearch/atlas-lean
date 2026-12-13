# General polar multiplicities do not depend on the projection

Let $X$ be a reduced complex analytic space of pure dimension $d$, with nonsingular part $X^\circ$, let $x\in X$, and choose a local embedding $(X,x)\subset(\mathbb C^N,x)$. Set $P_0(X,x)=(X,x)$. For $1\le k\le d-1$ and a linear subspace $D\subseteq\mathbb C^N$ of codimension $d-k+1$, let $p:\mathbb C^N\to\mathbb C^{d-k+1}$ be a linear projection with kernel $D$. A point $y\in X^\circ$ is critical for the restriction of $p$ to $X^\circ$ exactly when $\dim(T_{X,y}\cap D)\ge k$. Write $P_k(X,x;D)$ for the closure in $X$ of the set of these critical points, near $x$.

For every $k$ with $1\le k\le d-1$ there is a dense Zariski open subset $U_k$ of the Grassmannian of linear subspaces of codimension $d-k+1$ of $\mathbb C^N$ with the following properties. For $D\in U_k$, $P_k(X,x;D)$ is a closed analytic subspace of a neighbourhood of $x$ in $X$ that is empty or of pure codimension $k$ in $X$, and its multiplicity at $x$ is the same for all $D\in U_k$. This multiplicity depends only on the isomorphism class of the germ $(X,x)$.

## Depends on

- [Hilbert–Samuel multiplicity](../../../../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-samuel-multiplicity.md)

## Proof depends on

None.

## Expansion

- Teissier's proof (Chapter IV, §1 and §3) uses the Nash modification of $X$, Kleiman's transversality theorem for the Schubert varieties $\{T:\dim(T\cap D)\ge k\}$ of the Grassmannian of $d$-planes, and Kempf's resolution of determinantal varieties, which gives a family of polar varieties equimultiple along a parameter line.

## Sources

- B. Teissier, "Variétés polaires II: multiplicités polaires, sections planes, et conditions de Whitney", in *Algebraic Geometry (La Rábida, 1981)*, Lecture Notes in Mathematics 961 (Springer, 1982), 314–491, Chapter IV, introduction, printed p. 417, for the convention $P_0(X,x)=(X,x)$; §1, Proposition-Definition 1 (1.2), Proposition 2 (1.3), Corollary 1.3.2 and its proof, and Definition 1.4, printed pp. 418–421; and §3, Theorem 3.1, printed p. 425, in the case where the base $S$ is a point.
