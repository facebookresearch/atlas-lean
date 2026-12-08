# Flat pullback preserves codimension support

For a flat morphism $f\colon X'\to X$ of noetherian schemes essentially of
finite type over a field, pullback is exact on coherent sheaves and takes
$\mathcal M^p(X)$ to $\mathcal M^p(X')$, where $\mathcal M^p$ denotes the
sheaves whose support has codimension at least $p$.

## Proof sketch

For a generic point $z'$ of the inverse image of the support, put $z=f(z')$.
The induced map $\mathcal O_{X,z}\to\mathcal O_{X',z'}$ is flat local, and the
extension of the maximal ideal of $\mathcal O_{X,z}$ is primary for the
maximal ideal of $\mathcal O_{X',z'}$. The local dimension formula therefore
gives $\dim\mathcal O_{X',z'}=\dim\mathcal O_{X,z}$, which compares the
codimensions. Flatness gives exactness of tensor pullback on affine charts,
and finite presentation gives coherence on the noetherian target.

## Depends on

- [Quillen G-theory of a noetherian scheme](../quillen-g-theory.md)
- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphism-of-schemes.md)

## Proof depends on

- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../../../../RingTheory/local-rings/height-equals-dimension-localization.md)
- [Tensoring with a flat module preserves exactness](../../../../RingTheory/modules/tensor-with-a-flat-module-preserves-exactness.md)

## Sources

- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), §5, the support filtration and flat pullback, pp. 130–131 (PDF pp. 46–47), citing EGA IV, 6.1.3 for the local dimension equality.
