# Ward-Keller theorem: eigenvalues of domains with small holes have expansions in powers of 1/log(epsilon) in two dimensions

Removing a small hole of size epsilon from a domain shifts Laplacian eigenvalues by order epsilon in three dimensions but by an infinite series in 1/log(epsilon) in two dimensions, which Ward and Keller sum by a Green-function method.

Let $\Omega\subset\mathbb R^d$, $d\in\{2,3\}$, be bounded and smooth, $x_0\in\Omega$, and let $\Omega_\varepsilon=\Omega\setminus(x_0+\varepsilon\overline{\mathcal D})$ for a fixed compact set $\mathcal D$ containing the origin. Let $\lambda_0$ be a simple Dirichlet eigenvalue of $-\Delta$ on $\Omega$ with $L^2$-normalized eigenfunction $u_0$, and $\lambda(\varepsilon)$ the corresponding eigenvalue on $\Omega_\varepsilon$ with Dirichlet conditions on the hole. Let $C$ be the capacitance of $\mathcal D$ (with $C=1$ for the unit ball) in $d=3$, and in $d=2$ let $\nu=-1/\log(\varepsilon d_{\mathcal D})$ with $d_{\mathcal D}$ the logarithmic capacity of $\mathcal D$.

**Theorem (Ward and Keller, 1993).** Under the hypotheses above, as $\varepsilon\to0$:

$$
d=3:\ \lambda(\varepsilon)=\lambda_0+4\pi C\varepsilon\,u_0(x_0)^{2}+O(\varepsilon^{2});\qquad d=2:\ \lambda(\varepsilon)=\lambda_0+2\pi\nu\,u_0(x_0)^{2}+O(\nu^{2}).
$$

In two dimensions the error is only a power of $\nu$, so the expansion converges slowly; the source sums all logarithmic terms through a modified Green function of the Helmholtz operator, giving an approximation accurate to all orders in $\nu$, and extends the method to several holes and other operators.

## Depends on

None.

## Proof depends on

- [Free-space fundamental solution of the negative Laplacian](../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Eigenvalue problems with small holes and matched asymptotic expansions.
2. Inner capacitance problem; logarithmic gauge functions in two dimensions.
3. Summation of all logarithmic terms via the Green function (with the free-space fundamental solution as inner behaviour).
4. Applications to principal eigenvalues and decay rates of diffusion with traps.

## Sources

- [M. J. Ward and J. B. Keller, *Strong localized perturbations of eigenvalue problems*, SIAM Journal on Applied Mathematics 53(3) (1993), 770-798.](https://doi.org/10.1137/0153038)
