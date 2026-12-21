# Mie–Elsasser poloidal–toroidal decomposition on spherical shells

Backus, Parker and Constable (1996, Ch. 5, §5.2.1-5.2.2, pp. 173-179), crediting the representation to Mie (1908) and Elsasser (1946), state that on a spherical shell, every smooth solenoidal vector field with zero net flux through spheres is the sum of a poloidal and a toroidal field, and that their two defining scalars are unique once they are normalized to have zero mean on every sphere.

Let $0\le{r_1}<r_2\le\infty$, and let $V=\{\mathbf{x}\in\mathbb{R}^3:r_1<|\mathbf{x}|<r_2\}$ if $r_1>0$, and $V=\{\mathbf{x}\in\mathbb{R}^3:|\mathbf{x}|<r_2\}$ (the origin included) if $r_1=0$, with $r=|\mathbf{x}|$. Let $\mathbf{B}\in{C^\infty}(V;\mathbb{R}^3)$ satisfy $\nabla\cdot\mathbf{B}=0$. If $r_1>0$, assume also that the flux through every sphere $S_r=\{|\mathbf{x}|=r\}$ vanishes:

$$
\int_{S_r}\mathbf{B}\cdot\hat{\mathbf{r}}\,dS=0,\qquad{r_1}<r<r_2.
$$

Let $\mathcal{L}^2=-r^2\nabla_H^2$ be the angular Laplacian operator, with eigenvalues $l(l+1)$ on spherical harmonics of degree $l$. Backus, Parker and Constable (1996, Ch. 5, §5.2.1-5.2.2, pp. 173-179) state that there exist $P,T\in{C^\infty}(V)$ with the following properties:

$$
\mathbf{B}=\nabla\times\nabla\times(P\mathbf{x})+\nabla\times(T\mathbf{x}),\qquad\int_{S_r}P\,dS=\int_{S_r}T\,dS=0\quad\text{for each }r.
$$

They state that the scalars are determined sphere by sphere through:

$$
\mathcal{L}^2P=\mathbf{x}\cdot\mathbf{B},\qquad\mathcal{L}^2T=\mathbf{x}\cdot(\nabla\times\mathbf{B}),
$$

and that under the zero-mean normalization the scalars are unique. By the same source, without the normalization $P$ and $T$ are unique up to adding arbitrary functions of $r$ alone, the poloidal part $\nabla\times\nabla\times(P\mathbf{x})$ carries all of $\hat{\mathbf{r}}\cdot\mathbf{B}$, and the toroidal part $\nabla\times(T\mathbf{x})$ is everywhere tangent to the spheres $S_r$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mie, G. (1908). Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen. *Annalen der Physik* 330(3), pp. 377-445, [DOI:10.1002/andp.19083300302](https://doi.org/10.1002/andp.19083300302), credited for the representation as presented in Backus, Parker and Constable (1996), Ch. 5, §5.2.1-5.2.2, pp. 173-179 (not read; unverified).
- Elsasser, W. M. (1946). Induction effects in terrestrial magnetism. Part I. Theory. *Physical Review* 69(3-4), pp. 106-116, [DOI:10.1103/physrev.69.106](https://doi.org/10.1103/physrev.69.106), credited for the representation as presented in Backus, Parker and Constable (1996), Ch. 5, §5.2.1-5.2.2, pp. 173-179 (not read; unverified).
- Backus, G. (1986). Poloidal and toroidal fields in geomagnetic field modeling. *Reviews of Geophysics* 24(1), pp. 75-109, [DOI:10.1029/rg024i001p00075](https://doi.org/10.1029/rg024i001p00075), credited for the representation as presented in Backus, Parker and Constable (1996), Ch. 5, §5.2.1-5.2.2, pp. 173-179 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition. Cambridge University Press, Ch. 5, §5.2 "The Mie Representation of Vector Fields" (§5.2.1 "Solenoidal Vector Fields" and §5.2.2 "Poloidal and Toroidal Fields"), pp. 173-182 (not read; unverified).
