# Bhamidi–van der Hofstad–Komjáthy front of the epidemic spread on random graphs

For an SI epidemic with i.i.d. continuous transmission times on a configuration-model graph whose degrees satisfy an $X^2\log^+X$ moment condition, the fraction infected by time $\log n/\lambda_n+t$ converges in distribution to a deterministic curve evaluated at a random time shift.

Let $D_1,\dots,D_n$ be i.i.d. copies of a degree $D$ with $\mathbb{P}(D\ge 2)=1$, $\mathbb{E}[D^2\log^+D]<\infty$ and $\nu=\mathbb{E}[D(D-1)]/\mathbb{E}[D]>1$; if $\sum_iD_i$ is odd, add one to the degree of a uniformly chosen vertex. Pair the half-edges uniformly at random, then erase self-loops and replace multiple edges by single edges to obtain the simple graph $G_n$ on which the epidemic runs. Give each of the two directed versions of every edge of $G_n$ an independent passage time with a continuous distribution function $F_Y$ on $(0,\infty)$, and start the infection at a uniformly chosen vertex. Let $\lambda>0$ solve $\nu\int_0^\infty e^{-\lambda y}\,dF_Y(y)=1$, and let $\lambda_n$ solve the same equation with $\nu$ replaced by $\nu_n=\sum_iD_i(D_i-1)/\sum_iD_i$ computed from the adjusted degrees (defined with probability tending to one).

**Theorem (Bhamidi, van der Hofstad and Komjáthy, 2014).** Under the hypotheses above, there are a deterministic nondecreasing function $f$ with $f(t)\to 0$ as $t\to-\infty$ and $f(t)\to 1$ as $t\to\infty$ and a positive random variable $W$, the martingale limit of the branching process approximating the early epidemic, such that for every $t\in\mathbb{R}$

$$
\frac{1}{n}\,\#\Bigl\{v:\ v\text{ infected by time }\frac{\log n}{\lambda_n}+t\Bigr\}\ \xrightarrow{\ d\ }\ f\Bigl(t+\frac{\log W}{\lambda}\Bigr)\qquad(n\to\infty),
$$

so the epidemic curve has a deterministic shape and the only randomness at the macroscopic scale is a time shift set by the start of the outbreak; the $X^2\log^+X$ condition is the Kesten–Stigum-type condition ensuring that $W$ is nondegenerate.

## Depends on

None.

## Proof depends on

- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)
- [Site and bond percolation on configuration-model networks](../../../../GraphTheory/social-networks/complex-network-structure-and-cascades/configuration-model-site-and-bond-percolation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Configuration model, local weak convergence to a branching process and the Malthusian parameter $\lambda$.
2. Coupling of the early infection with a continuous-time branching process and its martingale limit $W$.
3. Concentration of the middle phase and the shifted deterministic epidemic curve.

## Sources

- [S. Bhamidi, R. van der Hofstad and J. Komjáthy, *The front of the epidemic spread and first passage percolation*, Journal of Applied Probability 51A (2014), 101-121](https://doi.org/10.1239/jap/1417528470)
