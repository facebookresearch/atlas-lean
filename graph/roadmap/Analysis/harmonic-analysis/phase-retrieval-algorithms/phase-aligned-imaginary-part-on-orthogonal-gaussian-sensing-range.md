# Phase-aligned imaginary part on the orthogonal Gaussian sensing range

**Lemma (Waldspurger, Lemma 3.4).** There are universal constants $C_1,C_2,M>0$ with the following property. Let $m,n$ be any positive integers with $m\ge Mn$. Fix any $x_0\in\mathbb C^n\setminus\{0\}$ before drawing $A\in\mathbb C^{m\times n}$ with all real and imaginary entry parts independent and distributed as $\mathcal N(0,1/2)$. Write $y=Ax_0\in\mathbb C^m$, let $\|\cdot\|_2$ be the Euclidean norm, and use $\operatorname{phase}(w)=w/|w|$ for $w\ne 0$ and $\operatorname{phase}(0)=1$. For $v\in\mathbb C^m$ and $1\le j\le m$, write $y_j$ and $v_j$ for the $j$th coordinates of $y$ and $v$. With probability at least $1-C_1e^{-C_2m}$ over the draw of $A$, the following holds simultaneously for every $v$ in the image of $A$ with $\sum_{j=1}^m\overline{y_j}v_j=0$:

$$
\left\|\left(\operatorname{Im}\!\left(v_j\overline{\operatorname{phase}(y_j)}\right)\right)_{j=1}^m\right\|_2
\le \frac45\|v\|_2.
$$

Here the overline denotes complex conjugation and $\operatorname{Im}$ denotes the imaginary part.

## Sources

- I. Waldspurger, *Phase retrieval with random Gaussian sensing vectors by alternating projections*, IEEE Trans. Inform. Theory 64 (2018), 3301–3312, [doi:10.1109/TIT.2018.2800663](https://doi.org/10.1109/TIT.2018.2800663). In [arXiv:1609.03088v1](https://arxiv.org/pdf/1609.03088v1), see §1.1 for the phase convention, §2.1, equation (4), for the sensing model, and §3.1, Lemma 3.4 (p. 11), for the bound.
