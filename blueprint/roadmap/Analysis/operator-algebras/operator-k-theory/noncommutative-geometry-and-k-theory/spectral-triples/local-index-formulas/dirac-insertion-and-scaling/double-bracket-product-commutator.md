# The product-commutator identity for double brackets

Use the even double-bracket setting with $p\ge1$. Put $\delta_DX_j=DX_j-(-1)^{d_j}X_jD$. For $1\le j\le p$, let $L_j$ be the double bracket obtained by replacing the adjacent pair $X_{j-1},X_j$ by $X_{j-1}X_j$. If $j<p$, let $R_j$ instead replace $X_j,X_{j+1}$ by $X_jX_{j+1}$; set $R_p=\langle\langle X_pX_0,X_1,\ldots,X_{p-1}\rangle\rangle_z$. All other entries retain their original order. Then

$$L_j-R_j=\langle\langle X_0,\ldots,[\Delta,X_j],\ldots,X_p\rangle\rangle_z
-(-1)^{d_0+\cdots+d_{j-1}}\langle X_0,\ldots,\delta_DX_j,\ldots,X_p\rangle_z.$$

The displayed replacements occupy slot $j$ in the full original tuple. The replaced graded commutator has degree $d_j+1$ modulo two.

## Proof sketch

Expand the weighted insertions of $D$ and apply the product-commutator identity of the multiple zeta bracket. The resolvent commutes with $D$. Terms in which $D$ crosses the replaced factor give the ordinary bracket with $\delta_DX_j$ and the negative prefix sign; the remaining terms give the double bracket with $[\Delta,X_j]$. Cyclic invariance supplies the wrap-around case $j=p$.

## Depends on

- [The graded Dirac-insertion double bracket](dirac-insertion-double-bracket.md)

## Proof depends on

- [Contraction of a Laplacian commutator in the bracket](../multiple-zeta-brackets/multiple-zeta-commutator-contraction.md)
- [Supercyclicity of the multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-supercyclicity.md)
- [Cyclic invariance of the graded double bracket](double-bracket-cyclic-identity.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma 7.4 equation (7.3) and the endpoint convention in Remark 7.5, p.110; ordinary product identity in Lemma 5.2, p.104.
