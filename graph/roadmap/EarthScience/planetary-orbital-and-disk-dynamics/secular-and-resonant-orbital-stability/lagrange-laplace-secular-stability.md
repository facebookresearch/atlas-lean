# Lagrange–Laplace secular stability theorem for planetary systems

In the linear secular theory of a planetary system the eccentricities and inclinations stay bounded for all time because weighted sums of their squares are conserved.

Let planets of masses $m_1,\dots,m_N$ orbit a star of mass $M$ with fixed distinct semi-major axes $a_j$ and mean motions $n_j$, where $n_j^2a_j^3=G(M+m_j)$. Write $h_j=e_j\sin\varpi_j$, $k_j=e_j\cos\varpi_j$, $p_j=I_j\sin\Omega_j$, $q_j=I_j\cos\Omega_j$ for eccentricity $e_j$, longitude of pericenter $\varpi_j$, inclination $I_j$ and node $\Omega_j$. For $j\ne k$ let $\alpha_{jk}=\min(a_j,a_k)/\max(a_j,a_k)$, let $\bar\alpha_{jk}=\alpha_{jk}$ if $a_j<a_k$ and $\bar\alpha_{jk}=1$ if $a_j>a_k$, and let

$$
b_s^{(l)}(\alpha)=\frac{1}{\pi}\int_0^{2\pi}\frac{\cos(l\psi)}{(1-2\alpha\cos\psi+\alpha^2)^s}\,d\psi
$$

be the Laplace coefficients. Truncating the orbit-averaged perturbing function at first order in the planetary masses and second order in eccentricities and inclinations gives the Lagrange–Laplace system

$$
\dot{h}_j=\sum_{k=1}^N A_{jk}k_k,\qquad \dot{k}_j=-\sum_{k=1}^N A_{jk}h_k,\qquad \dot{p}_j=\sum_{k=1}^N B_{jk}q_k,\qquad \dot{q}_j=-\sum_{k=1}^N B_{jk}p_k,
$$

with

$$
A_{jj}=-B_{jj}=\frac{n_j}{4}\sum_{k\ne j}\frac{m_k}{M+m_j}\alpha_{jk}\bar\alpha_{jk}b_{3/2}^{(1)}(\alpha_{jk}),\qquad A_{jk}=-\frac{n_j}{4}\frac{m_k}{M+m_j}\alpha_{jk}\bar\alpha_{jk}b_{3/2}^{(2)}(\alpha_{jk}),\qquad B_{jk}=\frac{n_j}{4}\frac{m_k}{M+m_j}\alpha_{jk}\bar\alpha_{jk}b_{3/2}^{(1)}(\alpha_{jk}).
$$

Let $\Lambda_j=m_jn_ja_j^2$ and $\Lambda=\mathrm{diag}(\Lambda_1,\dots,\Lambda_N)$. Then:

1. The matrices $\Lambda A$ and $\Lambda B$ are symmetric, so $A$ and $B$ are diagonalizable with real eigenvalues $g_1,\dots,g_N$ and $s_1,\dots,s_N$, and every solution is a finite sum of the form $h_j(t)=\sum_ke_{jk}\sin(g_kt+\beta_k)$, $k_j(t)=\sum_ke_{jk}\cos(g_kt+\beta_k)$, and likewise for $p_j,q_j$ with the frequencies $s_k$.

2. The quantities

    $$
    \sum_{j=1}^N\Lambda_j(h_j^2+k_j^2)\qquad\text{and}\qquad\sum_{j=1}^N\Lambda_j(p_j^2+q_j^2)
    $$

    are constant along every solution.

3. Hence for all $t\in\mathbb{R}$ and every $j$, $e_j(t)^2\le\Lambda_j^{-1}\sum_k\Lambda_ke_k(0)^2$ and $I_j(t)^2\le\Lambda_j^{-1}\sum_k\Lambda_kI_k(0)^2$: within this secular approximation the eccentricities and inclinations remain bounded and the system is stable.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Sources

- J.-L. Lagrange, Théorie des variations séculaires des éléments des planètes, Parts I and II, *Nouveaux Mémoires de l'Académie Royale des Sciences et Belles-Lettres de Berlin* (années 1781 and 1782), credited for the linear secular equations, as presented in C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 7 (Secular Perturbations), Sections 7.2 and 7.7, pp. 274-320, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read; unverified).
- P.-S. Laplace, Mémoire sur les inégalités séculaires des planètes et des satellites, *Mémoires de l'Académie Royale des Sciences de Paris* (année 1784), credited for the conserved weighted sums and the resulting bounds on eccentricities and inclinations, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 5.2 (Lagrange–Laplace theory), pp. 267-276 (not read; unverified).
- C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 7 (Secular Perturbations), Section 7.7 (Generalised secular perturbations), pp. 274-320, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817), for the coefficients $A_{jk}$ and $B_{jk}$ of the N-planet system (not read; unverified).
