# The singular homology Mayer–Vietoris sequence

Let $X=U\cup V$ be an open cover by two sets. For any abelian group $G$
there is a natural long exact sequence

$$
\cdots\to H_n(U\cap V;G)\xrightarrow{(i_*,-j_*)}
H_n(U;G)\oplus H_n(V;G)\xrightarrow{k_*+\ell_*}
H_n(X;G)\xrightarrow{\partial}H_{n-1}(U\cap V;G)\to\cdots.
$$

Here $i,j$ are the inclusions of the intersection and $k,\ell$ the two
inclusions into $X$. In degree zero this unreduced sequence ends in
$H_0(X;G)\to 0$. The sign convention is fixed by the short exact
sequence of the two small-chain summands.

## Depends on

- [Singular homology with coefficients](singular-homology-functor.md): the maps in the sequence are induced by the inclusions, with coefficient group $G$.
- [Exactness of sequences of groups](../../../Algebra/modules/exact-sequence-groups.md): images and kernels agree at successive terms.
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [A support-preserving retraction onto small singular chains](subdivision-and-small-chains/support-preserving-small-chain-retraction.md): replace the small-chain subcomplex by the singular complex of $X$ on homology.

## Proof sketch

At the chain level, the map from $U\cap V$ inserts a chain with
opposite signs in the two summands, and the map to small chains
adds the summands. For the connecting map, split a small cycle into
its two summands and take the boundary of the first. The two
boundaries have opposite signs and are supported on the intersection.
The same split-and-boundary formula gives exactness by lifting cycles
and changing the lifts by intersection chains.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Mayer–Vietoris Sequences” and “Homology with Coefficients”.
