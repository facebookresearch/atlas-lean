# Discrete weak form of an explicit conservative scheme

Let $f$, $p$, $q$, $F$, $\Delta x$, $\lambda$, $\Delta t = \lambda \, \Delta x$, the initial values $U^0$, the iterates
$U^n$ and the interface fluxes $F_{j+1/2}^n = F(U_{j-p}^n, \dots, U_{j+q}^n)$ be as in
[Explicit conservative scheme with a consistent numerical flux](explicit-conservative-scheme-with-a-consistent-numerical-flux.md).
The initial values and the numerical flux are arbitrary: neither consistency nor a Lipschitz bound is assumed. Let
$(\varphi_j^n)_{j \in \mathbb{Z}, \, n \ge 0}$ be real numbers of which only finitely many are nonzero. Then

$$
\Delta x \sum_{j \in \mathbb{Z}} U_j^0 \varphi_j^0
+ \Delta x \sum_{n \ge 1} \sum_{j \in \mathbb{Z}} U_j^n \bigl( \varphi_j^n - \varphi_j^{n-1} \bigr)
+ \Delta t \sum_{n \ge 0} \sum_{j \in \mathbb{Z}} F_{j+1/2}^n \bigl( \varphi_{j+1}^n - \varphi_j^n \bigr) = 0,
$$

where each sum has only finitely many nonzero terms. If every $\varphi_j^n$ is zero, all three sums are zero.

## Depends on

- [Explicit conservative scheme with a consistent numerical flux](explicit-conservative-scheme-with-a-consistent-numerical-flux.md)

## Proof depends on

- [Explicit conservative scheme with a consistent numerical flux](explicit-conservative-scheme-with-a-consistent-numerical-flux.md)

## Sources

- T. Gallouët, R. Herbin and J.-C. Latché, On the weak consistency of finite volumes schemes for conservation laws on general meshes, *SeMA Journal* 76 (2019) 581–594, <https://doi.org/10.1007/s40324-019-00194-x>, read in the authors' version in the HAL open archive ([hal-02055794v2](https://hal.science/hal-02055794v2)), proof of Theorem 5.1, Section 5, pp. 9–11 of that version: the scheme is multiplied by the values of a test function and summed over cells and time steps, the time term is reordered into $\tilde T_{1,1} + \tilde T_{1,2} + R_1$, and the flux term is reordered over the interior faces. The identity above is the case of uniform one-dimensional cells, with $\tilde T_{1,1}$ and $R_1$ combined into the single time difference; that combination is derived here.
