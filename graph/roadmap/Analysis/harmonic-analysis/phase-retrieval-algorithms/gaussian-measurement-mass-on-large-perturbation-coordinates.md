# Gaussian measurement mass on large-perturbation coordinates

**Lemma (Waldspurger, Lemma 3.3).** For every $\eta>0$ there are constants $C_1,C_2,M,\gamma>0$, depending only on $\eta$, with the following property. Let $m,n$ be any positive integers with $m\ge Mn$. Fix any $x_0\in\mathbb C^n\setminus\{0\}$ before drawing $A\in\mathbb C^{m\times n}$ with all real and imaginary entry parts independent and distributed as $\mathcal N(0,1/2)$. Write $y=Ax_0\in\mathbb C^m$ and let $\|\cdot\|_2$ be the Euclidean norm. For $v\in\mathbb C^m$ and $1\le j\le m$, write $y_j$ and $v_j$ for the $j$th coordinates of $y$ and $v$, and set $I(v)=\{j\in\{1,\ldots,m\}: |v_j|\ge |y_j|\}$. With probability at least $1-C_1e^{-C_2m}$ over the draw of $A$, the following holds simultaneously for every $v$ in the image of $A$ with $\|v\|_2<\gamma\|y\|_2$:

$$
\left(\sum_{j\in I(v)} |y_j|^2\right)^{1/2}\le \eta\|v\|_2.
$$

## Sources

- I. Waldspurger, *Phase retrieval with random Gaussian sensing vectors by alternating projections*, IEEE Trans. Inform. Theory 64 (2018), 3301–3312, [doi:10.1109/TIT.2018.2800663](https://doi.org/10.1109/TIT.2018.2800663). In [arXiv:1609.03088v1](https://arxiv.org/pdf/1609.03088v1), see §2.1, equation (4), for the sensing model and §3.1, Lemma 3.3 (p. 11), for the bound.
