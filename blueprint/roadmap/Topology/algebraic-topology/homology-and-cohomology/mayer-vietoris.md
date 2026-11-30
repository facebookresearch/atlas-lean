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

- [Singular homology](../singular-homology/README.md)

## Proof depends on

- [Small singular chains for an open cover](small-singular-chains.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Mayer–Vietoris Sequences”; §3.1, “Homology and Cohomology with Coefficients”.
