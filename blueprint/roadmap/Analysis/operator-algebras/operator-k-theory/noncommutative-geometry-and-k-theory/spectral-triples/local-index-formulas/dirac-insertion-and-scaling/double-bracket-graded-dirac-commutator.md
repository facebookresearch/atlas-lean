# The graded Dirac commutator of a double bracket

In the even double-bracket setting, put $\delta_DX_j=DX_j-(-1)^{d_j}X_jD$. For $p\ge0$,

$$\sum_{j=0}^{p}(-1)^{d_0+\cdots+d_{j-1}}
\langle\langle X_0,\ldots,\delta_DX_j,\ldots,X_p\rangle\rangle_z
=2\sum_{j=0}^{p}\langle X_0,\ldots,X_j,\Delta,X_{j+1},\ldots,X_p\rangle_z.$$

The empty prefix at $j=0$ has sign $1$. The inner double bracket assigns degree $d_j+1$ modulo two to the replaced slot.

## Proof sketch

Apply the ordinary graded Dirac-commutator sum to each tuple with an inserted $D$, and collect the terms carrying the original operators. The commutator of the inserted odd operator with itself is $[D,D]_{\mathrm{gr}}=2D^2$. These contributions remain with the displayed positive sign. If the Laplacian is initially inserted before the first factor, move that single endpoint term to the last position using graded cyclicity; the Laplacian is even.

## Depends on

- [The graded Dirac-insertion double bracket](dirac-insertion-double-bracket.md)
- [The multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-bracket.md)

## Proof depends on

- [The summed graded-commutator bracket identity](../multiple-zeta-brackets/multiple-zeta-graded-commutator-sum.md)
- [Supercyclicity of the multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-supercyclicity.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma 7.6 equation (7.4) and its proof from Lemma 5.3, p.111; cyclic reindexing puts all Laplacian insertions after an original factor.
