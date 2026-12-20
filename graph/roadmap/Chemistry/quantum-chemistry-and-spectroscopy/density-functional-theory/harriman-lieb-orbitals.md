# Harriman–Lieb orbitals

Let $N$ be a positive integer and let $\rho:\mathbb R^3\to[0,\infty)$ be Lebesgue measurable with $\int_{\mathbb R^3}\rho(r)\,dr=N$. Write $r=(x,y,z)$ and let $m(t)=\int_{\mathbb R^2}\rho(t,y,z)\,dy\,dz$, setting $m$ to zero on the null set where this integral is infinite. Define the cumulative phase by

$$
\theta(x)=\frac{2\pi}{N}\int_{-\infty}^{x}m(t)\,dt.
$$

Choose the consecutive labels $0,\ldots,N-1$ for the $N$ orbitals; this is a choice of labels, not a restriction of the phase formula. The Harriman–Lieb spatial orbitals are the functions

$$
\phi_k(x,y,z)=\sqrt{\frac{\rho(x,y,z)}{N}}\,\exp\bigl(ik\theta(x)\bigr),\qquad 0\le k\le N-1,
$$

where $k$ is an integer and $i$ is the imaginary unit.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, "Universal Functionals in Density Functional Theory", in Density Functional Theory — Modeling, Mathematical Analysis, Computational Methods, and Applications, doi:10.1007/978-3-031-22340-2_3; arXiv:1912.10424v4 (2022), §4.3, Eq. (44), p. 20.
