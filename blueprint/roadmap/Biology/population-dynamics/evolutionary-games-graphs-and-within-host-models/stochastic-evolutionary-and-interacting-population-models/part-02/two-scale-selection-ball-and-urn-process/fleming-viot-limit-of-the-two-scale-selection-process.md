# Fleming–Viot limit of the two-scale selection process

Consider the two-scale selection particle process on $\{0,1/n,\dots,1\}$: $m$ groups of $n$ individuals; within-group Moran dynamics in which the individually favored type reproduces at rate $1+s$ with $s\ge 0$; group replication at rate $w(1+r\,k/n)$, with $w>0$ and $r\ge 0$, for a group with type-G fraction $k/n$, the offspring group replacing a uniformly chosen group.

**Theorem (weak selection scaling).** Suppose $n/m\to\theta\in(0,\infty)$, $w>0$ is fixed, $s=\sigma/n$ and $r=\rho/m$ with $\sigma\ge 0$ and $\rho\ge 0$, and speed up time by the factor $n$. If the initial positions are i.i.d. with law $\nu^{m,n}_0\to\nu_0$, then the rescaled empirical measure converges weakly, as $m,n\to\infty$, to the measure-valued process $\nu_t$ that solves the martingale problem: for every $f\in C^2([0,1])$,

$$
N_t(f)=\langle f,\nu_t\rangle-\langle f,\nu_0\rangle-\int_0^t\langle Af,\nu_z\rangle\,dz-w\theta\rho\int_0^t\!\!\int_0^1\!\!\int_0^1 f(x)\,y\,Q(\nu_z;dx,dy)\,dz
$$

is a martingale with

$$
\langle N(f)\rangle_t=2w\theta\int_0^t\!\!\int_0^1\!\!\int_0^1 f(x)f(y)\,Q(\nu_z;dx,dy)\,dz,
$$

where

$$
Af(x)=x(1-x)\big[f''(x)-\sigma f'(x)\big],\qquad Q(\nu;dx,dy)=\nu(dx)\big(\delta_x(dy)-\nu(dy)\big).
$$

This martingale problem has a unique solution, a Fleming–Viot process with mutation operator $A$, group fitness $V(x)=x$ with strength $w\theta\rho$, and resampling rate $2w\theta$.

## Sources

- Shishi Luo and Jonathan C. Mattingly, *Scaling limits of a model for selection at two scales*, arXiv:1507.00397 (2015), Theorem 4, Lemmas 12–13. <https://doi.org/10.48550/arXiv.1507.00397>. Published version: Nonlinearity 30(4) (2017), 1682–1707, <https://doi.org/10.1088/1361-6544/aa5499>; locators above refer to the arXiv version.
