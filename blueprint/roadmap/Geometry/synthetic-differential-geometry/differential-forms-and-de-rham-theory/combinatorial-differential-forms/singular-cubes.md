# Singular cubes and their boundary

Let $\mathcal E$ be a topos, $R$ a commutative ring object and $M$ an object. A **singular $k$-cube**
in $M$ is a map $g:R^k\to M$; these form the object $S_{[k]}(M)=M^{R^k}$. For $a\in R$ and
$i=1,\dots,k$ let $\delta^a_i:R^{k-1}\to R^k$ insert $a$ as $i$th coordinate; the **faces** of $g$ are
$\partial^a_ig=g\circ\delta^a_i$ for $a\in\{0,1\}$. For $a,b\in R$ let $[a,b]:R\to R$ be the affine map
$t\mapsto(1-t)a+tb$, and let $g|_i[a,b]$ be $g$ precomposed with $[a,b]$ in the $i$th coordinate; the
pair $(g|_i[a,b],g|_i[b,c])$ is a **subdivision** of $g|_i[a,c]$ in the $i$th direction. The maps
$R^k\to R^k$ permuting the coordinates act on $S_{[k]}(M)$. With $C_k(M)$ the free abelian group on
$S_{[k]}(M)$, the **boundary** $\partial:C_k(M)\to C_{k-1}(M)$ is

$$
\partial g=\sum_{i=1}^k(-1)^i\bigl(\partial^0_ig-\partial^1_ig\bigr)
$$

on singular cubes, extended linearly.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §9.8, the cubical complex $S_{[\bullet]}(M)$ of singular cubes, its faces, symmetry and subdivision structure, and (9.8.7); §2.8. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
