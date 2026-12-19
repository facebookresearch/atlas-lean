# The four quaternion norms as indexed Pfister forms

**Lemma (Chapman–Tignol, norm-form interpretation, p. 1; Notation 1, p. 2; deduction of Theorem A, p. 3).** Let $x,y$ be algebraically independent over $\mathbb C$ and set $F=\mathbb C(x,y)$. For $a,b\in F^\times$, let $(a,b)_F$ be the four-dimensional $F$-algebra with basis $1,i,j,ij$ and relations $i^2=a$, $j^2=b$, and $ij=-ji$. Its reduced norm at $x_0+x_1i+x_2j+x_3ij$ is $x_0^2-ax_1^2-bx_2^2+abx_3^2$.

Angle brackets list the diagonal entries of a symmetric bilinear form. The two-fold Pfister form $\langle1,-a\rangle\otimes\langle1,-b\rangle$ is defined on the tensor product of the two binary form spaces: the pairing of two simple tensors is the product of the pairings in their respective factors. Its diagonal entries in the product basis, ordered with the first factor varying first, are $1,-a,-b,ab$.

For $d=(d_1,d_2)\in\{0,1\}^2$, define the ordered pairs $(a_d,b_d)$ as follows. At $d=(0,0)$ take $(x,y)$. Otherwise, remove the parameter at the first nonzero position of $d$ from the ordered list $(x,y)$, use the remaining parameter as $a_d$, and set $b_d=1+x^{d_1}y^{d_2}$. Put $\varphi_d=\langle1,-a_d\rangle\otimes\langle1,-b_d\rangle$. Each $\varphi_d$ has the displayed diagonal form. Its quadratic form $w\mapsto\varphi_d(w,w)$ is isometric to the reduced norm of the corresponding quaternion algebra, by the coordinate map in the basis $1,i,j,ij$.

| Index $d$ | Quaternion algebra $(a_d,b_d)_F$ | Diagonal form $\varphi_d$ |
| --- | --- | --- |
| $(0,0)$ | $(x,y)_F$ | $\langle 1,-x,-y,xy\rangle$ |
| $(0,1)$ | $(x,y+1)_F$ | $\langle 1,-x,-(y+1),x(y+1)\rangle$ |
| $(1,0)$ | $(y,x+1)_F$ | $\langle 1,-y,-(x+1),y(x+1)\rangle$ |
| $(1,1)$ | $(y,xy+1)_F$ | $\langle 1,-y,-(xy+1),y(xy+1)\rangle$ |

## Depends on

- [Quaternion algebras with isotropic norm form split](../nonempty-alg-equiv-matrix-of-norm-form-e.md) records the quaternion norm in coordinates.

## Sources

- Adam Chapman and Jean-Pierre Tignol, *Linkage of Pfister forms over $\mathbb C(x_1,\ldots,x_n)$*, Annals of K-Theory **4** (2019), no. 3, 521–524, DOI `10.2140/akt.2019.4.521`. [arXiv:1903.02776v1](https://arxiv.org/abs/1903.02776v1), norm-form interpretation on p. 1, Notation 1 on p. 2, and the deduction of Theorem A on p. 3.
