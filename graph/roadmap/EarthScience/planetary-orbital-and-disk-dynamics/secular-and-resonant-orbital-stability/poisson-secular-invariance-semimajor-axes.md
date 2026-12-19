# Poisson's theorem on the secular invariance of planetary semi-major axes

In the perturbation expansion of the planetary problem in powers of the planetary masses, the semi-major axes acquire no purely secular terms at first or second order.

Consider $N$ planets of masses $\varepsilon\mu_1,\dots,\varepsilon\mu_N$ orbiting a star of mass $M$, with $\varepsilon>0$ a small parameter. Describe each planet by its osculating heliocentric elements, among them the semi-major axis $a_j$ and mean longitude $\lambda_j$, which satisfy Lagrange's planetary equation

$$
\frac{da_j}{dt}=\frac{2}{n_ja_j}\frac{\partial\mathcal{R}_j}{\partial\lambda_j},
$$

where $n_j$ is the mean motion and $\mathcal{R}_j$ is the disturbing function of planet $j$, expanded as a Fourier series in the mean longitudes with coefficients depending on the other elements. Expand every element in powers of $\varepsilon$ by successive approximation about the unperturbed Keplerian motion, $a_j(t)=a_j^{(0)}+\varepsilon a_j^{(1)}(t)+\varepsilon^2a_j^{(2)}(t)+O(\varepsilon^3)$, and assume the unperturbed mean motions are non-resonant: $k_1n_1+\dots+k_Nn_N\ne0$ for every nonzero integer vector $(k_1,\dots,k_N)$ occurring in the expansion. Then:

1. (Lagrange) $a_j^{(1)}(t)$ is a finite or convergent sum of purely periodic terms in $t$ and contains no secular term.

2. (Poisson) $a_j^{(2)}(t)$ contains no pure secular term, that is no term of the form $ct$ with $c$ a nonzero constant; it consists of periodic terms and mixed terms of the form $t$ times a trigonometric polynomial of zero mean.

Thus to second order in the masses the semi-major axes, and hence the mean motions, undergo no monotonic secular drift.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Sources

- S. D. Poisson, Mémoire sur les inégalités séculaires des moyens mouvements des planètes, *Journal de l'École Polytechnique* 8, cahier 15 (1809), pp. 1-56, credited for part 2, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 4.5.1 (Analytic results), pp. 248-252 (not read; unverified).
- J.-L. Lagrange, Sur l'altération des moyens mouvements des planètes, *Nouveaux Mémoires de l'Académie Royale des Sciences et Belles-Lettres de Berlin* (année 1776), credited for part 1, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 4.5.1 (Analytic results), pp. 248-252 (not read; unverified).
- C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999), Chapter 6 (The Disturbing Function), Section 6.8 (Lagrange's planetary equations), pp. 225-273, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817), for the equation for $da_j/dt$ (not read; unverified).
