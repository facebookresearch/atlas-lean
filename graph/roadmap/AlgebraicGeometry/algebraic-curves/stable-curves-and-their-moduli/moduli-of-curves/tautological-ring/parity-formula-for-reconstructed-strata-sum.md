# Parity formula for the reconstructed strata sum

Let $g,n,d\ge0$ be integers with $2g-2+n>0$ and let $\mathbf a=(a_1,\ldots,a_n)\in\{0,1\}^n$. Define $U_{g,n}^d(\mathbf a;\phi)$ as the codimension-$d$ part of the formal graph expression of the [Chow reconstruction limit](projective-line-chow-reconstruction-limit.md) on inputs $h^{a_i}$, where $h^0=1$ and $h^1=h$. To form this expression in $\mathcal S_{g,n}^d\otimes_{\mathbb Q}\mathbb Q[\phi,\phi^{-1}]$, replace each extra-marking pushforward by the formal $\kappa$-class rule in [Pixton's parity-decorated strata sum](pixton-parity-decorated-strata-sum.md) and replace each gluing pushforward by the formal decorated graph. Keep the weights $1/|\operatorname{Aut}\Gamma|$ and $1/k!$ of reconstruction. Then without any restriction on $d$ beyond $d\ge0$,

$$
U_{g,n}^d(\mathbf a;1)=2^g P_{g,n}^d(\mathbf a)\quad\text{in }\mathcal S_{g,n}^d.
$$

## Depends on

- [The Chow reconstruction limit of equivariant projective-line theory](projective-line-chow-reconstruction-limit.md)
- [Pixton's parity-decorated strata sum](pixton-parity-decorated-strata-sum.md)

## Proof depends on

- [The degree-zero theory and inverse reconstruction matrix](projective-line-chow-reconstruction-limit.md)
- [The leg, edge, and extra-marking factors](pixton-parity-decorated-strata-sum.md)

## Proof

Set $\phi=1$. At a flag of vertex $v$, encode the basis vectors $1,h$ as $1,\zeta_v$ and multiply the encodings for all inputs of that vertex. If there are $b$ copies of $h$, their encoding is $\zeta_v^b$. Extracting the coefficient of $\zeta_v^{g(v)-1}$ keeps precisely those terms with $g(v)-1+b$ even. The degree-zero vertex theory multiplies those terms by $2^{g(v)}$.

The first column of $K(x)$ encodes as $A^{\mathrm{ev}}(x)+\zeta_v A^{\mathrm{odd}}(x)=A(\zeta_v x)$. The second column encodes as $B^{\mathrm{odd}}(x)+\zeta_v B^{\mathrm{ev}}(x)=\zeta_v B(\zeta_v x)$. These are the two leg factors. For an edge, first encode its two slots with separate parity variables $s,r$. The inverse pairing encodes as $s+r$, and $(K(x)\otimes K(y))\eta^{-1}$ encodes as $A(sx)\,rB(ry)+sB(sx)\,A(ry)$. Dividing their difference by $x+y$ yields the edge factor; the two parity variables are then specialized to those of the incident vertices. The extra-marking insertion encodes as $x(1-A(\zeta_v x))$, so the weighted forgetful sum is exactly $C_v$.

Finally, $\prod_v 2^{g(v)}=2^{g-h^1(\Gamma)}$. The factor $2^{-h^1(\Gamma)}$ and the unchanged automorphism weight reproduce the parity sum, leaving the common factor $2^g$.

## Remarks

For $(g,n,\mathbf a,d)=(0,4,(1,1,0,0),1)$ the single-vertex decoration in $P_{0,4}^1(\mathbf a)$ is $(5\kappa_1+7\psi_1+7\psi_2-5\psi_3-5\psi_4)/144$. For the three boundary graphs with partitions $12|34$, $13|24$, and $14|23$, the coefficients of the undecorated graphs are $5/144,-7/144,-7/144$, respectively. Indeed, the constant edge factor is $(5sr-7)/144$. The two mixed partitions each have one $h$-leg at each vertex, so their leg constants supply the factor $sr$ before parity extraction.

## Sources

- F. Janda, *Relations on $\overline{\mathcal M}_{g,n}$ via equivariant Gromov–Witten theory of $\mathbb P^1$*, Algebr. Geom. 4 (2017), [published article](https://content.algebraicgeometry.nl/2017-3/2017-3-018.pdf), (2.3), p. 316; (3.2), p. 318; (3.5), p. 322; and §3.6, pp. 323–324.
