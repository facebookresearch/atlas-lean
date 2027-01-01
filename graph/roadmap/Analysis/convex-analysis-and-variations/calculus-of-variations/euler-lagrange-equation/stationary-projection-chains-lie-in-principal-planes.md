# Stationary projection chains lie in principal planes

Let $1\le r\le d$, $N\ge2$ and $w_1,\ldots,w_N>0$. For $r$-dimensional subspaces $V_0,\ldots,V_N$ of $\mathbb C^d$ with orthonormal frames $E_j$ let

$$
S(V_0,\ldots,V_N)=\prod_{j=1}^N|\det(E_{j-1}^*E_j)|^{w_j},
$$

which does not depend on the frames. Let $S(V_0,\ldots,V_N)>0$, and suppose that the chain is stationary for fixed ends: for $1\le j\le N-1$ and every linear map $C\colon V_j\to V_j^\perp$ the derivative at $\varepsilon=0$ of $S$ is $0$, when $V_j$ is replaced by $\{v+\varepsilon Cv:v\in V_j\}$.

Then there are numbers $h_1,\ldots,h_r\ge0$, an orthonormal basis $e_1,\ldots,e_r$ of $V_0$ and unit vectors $g_i$ for the $i$ with $h_i>0$, orthogonal to each other and to $V_0$, with the following property. Put $s_{ji}=\sum_{k=1}^j\arctan(h_i/w_k)$. For $0\le j\le N$ the vectors

$$
\cos(s_{ji})e_i+\sin(s_{ji})g_i\quad(h_i>0),\qquad e_i\quad(h_i=0)
$$

are an orthonormal basis of $V_j$. Moreover $S(V_0,\ldots,V_N)=\prod_{i=1}^r\prod_{j=1}^N(1+h_i^2/w_j^2)^{-w_j/2}$.

The angles $s_{Ni}$ can be larger than $\pi/2$, so they need not be the principal angles of $V_0$ and $V_N$.

## Depends on

- [Principal angles of two subspaces of the same dimension](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/principal-angles-of-two-subspaces.md), for the link factors

## Proof depends on

- [Principal angles of two subspaces of the same dimension](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/principal-angles-of-two-subspaces.md), for the bases of $V_0$ and $V_1$
- [Jacobi's formula](../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/jacobi-s-formula/jacobi-det-derivative.md), for the first variation, with $\frac{d}{d\varepsilon}\log|f|=\operatorname{Re}(f'/f)$ for a differentiable function $f$ without zeros
- The inverse square root of a positive definite Hermitian matrix, for the orthonormal frame $(F+\varepsilon CF)(I+\varepsilon^2F^*C^*CF)^{-1/2}$ of the varied space (`Matrix.PosDef` and the continuous functional calculus `CFC.sqrt` in Mathlib)

## Expansion

The proof writes the two neighbours of $V_j$ as graphs over $V_j$. A source check looks for the statement in the literature on geodesics of Grassmann manifolds.

## Sources

The statement and its proof are derived here.
