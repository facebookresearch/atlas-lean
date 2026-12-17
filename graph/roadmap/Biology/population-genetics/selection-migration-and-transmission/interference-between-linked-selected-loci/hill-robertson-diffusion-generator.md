# Generator of the additive two-locus diffusion

Use the gamete ordering, frequencies, and parameters of the additive gametic sampling rule, but allow any starting point of the frequency simplex. In the large-population approximation, take $r$, $s$, and $c$ on the scale $1/N$ and omit terms of smaller order than $1/N$. With time measured in generations and free coordinates $x_1,x_2,x_3$ (so $x_4=1-x_1-x_2-x_3$), the diffusion generator is

$$
\mathcal L_N F(x)=\sum_{j=1}^3\left(\frac{x_j}{2}\bigl[r(u_j-p)+s(v_j-q)\bigr]-\varepsilon_j cD\right)\partial_jF(x)+\frac{1}{4N}\sum_{j,k=1}^3x_j(\delta_{jk}-x_k)\partial_j\partial_kF(x).
$$

Here $F$ is a real function twice continuously differentiable on a neighborhood of the simplex in the three free coordinates, $\partial_j$ denotes differentiation in $x_j$, and $\delta_{jk}$ equals $1$ for $j=k$ and $0$ otherwise.

## Depends on

- [Additive gametic sampling rule of Hill and Robertson](hill-robertson-additive-gamete-update.md)

## Proof depends on

None.

## Sources

- W. G. Hill and A. Robertson, "The effect of linkage on limits to artificial selection", Genetical Research 8 (1966), 269–294, doi:10.1017/S0016672300010156, §2, equations (3)–(6), pp. 270–271.
