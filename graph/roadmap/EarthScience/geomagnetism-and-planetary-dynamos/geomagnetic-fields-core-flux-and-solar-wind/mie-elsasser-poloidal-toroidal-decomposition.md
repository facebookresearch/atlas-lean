# Mie–Elsasser poloidal–toroidal decomposition on spherical shells

On a spherical shell, every smooth solenoidal vector field with zero net flux through spheres is the sum of a poloidal and a toroidal field. Their two defining scalars are unique once they are normalized to have zero mean on every sphere.

## Statement

Let $0\le{r_1}<r_2\le\infty$, and let $V=\{\mathbf{x}\in\mathbb{R}^3:r_1<|\mathbf{x}|<r_2\}$ if $r_1>0$, and $V=\{\mathbf{x}\in\mathbb{R}^3:|\mathbf{x}|<r_2\}$ (the origin included) if $r_1=0$, with $r=|\mathbf{x}|$. Let $\mathbf{B}\in{C^\infty}(V;\mathbb{R}^3)$ satisfy $\nabla\cdot\mathbf{B}=0$. If $r_1>0$, assume also that the flux through every sphere $S_r=\{|\mathbf{x}|=r\}$ vanishes:

$$
\int_{S_r}\mathbf{B}\cdot\hat{\mathbf{r}}\,dS=0,\qquad{r_1}<r<r_2.
$$

This integral is independent of $r$ by the divergence theorem, and it vanishes automatically when $r_1=0$. Let $\mathcal{L}^2=-r^2\nabla_H^2$ be the angular Laplacian operator, with eigenvalues $l(l+1)$ on spherical harmonics of degree $l$. Then there exist $P,T\in{C^\infty}(V)$ with the following properties:

$$
\mathbf{B}=\nabla\times\nabla\times(P\mathbf{x})+\nabla\times(T\mathbf{x}),\qquad\int_{S_r}P\,dS=\int_{S_r}T\,dS=0\quad\text{for each }r.
$$

The scalars are determined sphere by sphere through:

$$
\mathcal{L}^2P=\mathbf{x}\cdot\mathbf{B},\qquad\mathcal{L}^2T=\mathbf{x}\cdot(\nabla\times\mathbf{B}),
$$

and under the zero-mean normalization they are unique. Without the normalization, $P$ and $T$ are unique up to adding arbitrary functions of $r$ alone. The poloidal part $\nabla\times\nabla\times(P\mathbf{x})$ carries all of $\hat{\mathbf{r}}\cdot\mathbf{B}$. The toroidal part $\nabla\times(T\mathbf{x})$ is everywhere tangent to the spheres $S_r$.

## Remarks

The second equation is solvable because $\nabla\times\mathbf{B}$ has zero flux through every closed sphere. In a source-free region outside the conductor, $T=0$ and the poloidal scalar reproduces the Gauss expansion of the potential field.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mie, G. (1908). Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen. *Annalen der Physik*.
- Elsasser, W. M. (1946). Induction effects in terrestrial magnetism. Part I. Theory. *Physical Review* 69.
- Backus, G. (1986). Poloidal and toroidal fields in geomagnetic field modeling. *Reviews of Geophysics*.
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*. Cambridge University Press.
