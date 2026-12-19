# Polynomial cut-and-join recursion on the Lambert curve

**Theorem (Eynard–Mulase–Safnuk, Theorem 3.7, (3.12)).** Let $g\geq 0$ and $n\geq 1$ satisfy $2g-2+n>1$, so the lower types in the join and genus-reduction terms are stable whenever they occur. Write $L=\{1,\ldots,n\}$ and $t_I=(t_i)_{i\in I}$ for $I\subseteq L$. Let $F_{g,n}=\widehat H_{g,n}$ be the symmetric polynomial primitive of the normalized connected simple Hurwitz series in the coordinate $t=(1-z)^{-1}$ with $w=ze^{-z}$. For any coordinate variable $s$, put $D_s=s^2(s-1)\partial_s$, where $\partial_s$ is partial differentiation in $s$, and write $D_i=D_{t_i}$. Then

$$\left(2g-2+n+\sum_{i\in L}t_i^{-1}D_i\right)F_{g,n}(t_L)=J+R+S,$$

where the join term is

$$J=\sum_{i<j}t_it_j\frac{(t_i-1)D_iF_{g,n-1}(t_{L\setminus\{j\}})-(t_j-1)D_jF_{g,n-1}(t_{L\setminus\{i\}})}{t_i-t_j}-\sum_{i\ne j}t_iD_iF_{g,n-1}(t_{L\setminus\{j\}}),$$

the genus-reduction term is

$$R=\frac12\sum_{i\in L}\left. D_uD_v F_{g-1,n+1}(u,v,t_{L\setminus\{i\}})\right|_{u=v=t_i},$$

and the splitting term is

$$S=\frac12\sum_{i\in L}\sum_{\substack{g_1+g_2=g\\ J_1\sqcup J_2=L\setminus\{i\}}}^{\mathrm{stable}} D_iF_{g_1,|J_1|+1}(t_i,t_{J_1})\,D_iF_{g_2,|J_2|+1}(t_i,t_{J_2}).$$

Here $u$ and $v$ are independent variables prior to diagonal evaluation; $R$ is absent if $g=0$. The splitting sum uses ordered pairs of nonnegative genera and ordered decompositions of the remaining labels, retaining only $2g_k-1+|J_k|>0$ for both $k=1,2$.

The identity is the discrete Laplace transform of the connected cut-and-join equation (3.5). The one-part genus-zero contributions are moved to the left, giving the coefficient $1-\widehat\xi_{-1}(t_i)=1/t_i$ of $D_i$, with $\widehat\xi_{-1}(t)=1-1/t$. The two-part genus-zero transform is used in assembling the join terms; the resulting recursion is on primitives, before the local projection used to obtain the residue recursion.

## Depends on

- [Polynomiality of the stable ELSV transform on the Lambert curve](stable-elsv-transform-polynomiality.md)

## Proof depends on

- [Goulden–Jackson cut-and-join operator and PDE for Hurwitz numbers](goulden-jackson-cut-and-join-equation.md)
- [Unstable two-point Hurwitz differential on the Lambert curve](unstable-two-point-hurwitz-differential.md)

## Sources

- B. Eynard, M. Mulase, and B. Safnuk, *The Laplace transform of the cut-and-join equation and the Bouchard–Mariño conjecture on Hurwitz numbers*, Publ. Res. Inst. Math. Sci. 47 (2011), pp. 629–670, §2, (2.13), and §3, (3.5), (3.8)–(3.9), Theorem 3.7, (3.12), and Remark 3.8, [arXiv:0907.5224v3](https://arxiv.org/pdf/0907.5224).
