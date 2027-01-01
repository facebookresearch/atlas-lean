# Hölder boundary fragments

**Definition (Mammen–Tsybakov, §2, (9)–(10)).** Fix an integer $d\ge 2$, a smoothness parameter $\gamma>0$, and a constant $L>0$. Let $\ell$ be the largest integer strictly less than $\gamma$. Write $\Sigma(\gamma,L)$ for the class of functions $b:[0,1]^{d-1}\to[0,1]$ with continuous partial derivatives through order $\ell$ and with the following Taylor remainder bound, where $T_{b,u}$ is the Taylor polynomial of order $\ell$ at $u$ and the norm is Euclidean:

$$
|b(v)-T_{b,u}(v)|\le L\|v-u\|^\gamma\qquad(u,v\in[0,1]^{d-1}).
$$

The boundary fragment associated with $b$ is the portion of the cube below its graph. The class of fragments is

$$
G_b=\{(u,t)\in[0,1]^{d-1}\times[0,1]:0\le t\le b(u)\},\qquad
\mathcal G_{\mathrm{frag}}=\{G_b:b\in\Sigma(\gamma,L)\}.
$$

## Sources

- E. Mammen and A. B. Tsybakov, *Smooth discrimination analysis*, Annals of Statistics 27(6) (1999), §2, p. 1813, Taylor remainder condition preceding (9) and definitions (9)–(10). <https://doi.org/10.1214/aos/1017939240>
