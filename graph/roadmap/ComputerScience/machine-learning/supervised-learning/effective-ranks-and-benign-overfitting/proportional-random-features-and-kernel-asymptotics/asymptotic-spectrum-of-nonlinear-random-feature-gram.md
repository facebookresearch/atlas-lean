# Asymptotic spectrum of nonlinear random-feature Gram matrices

In the proportional limit $n, N, d \to \infty$ with $N/d \to \psi_1$ and $n/d \to \psi_2$, the empirical spectral distribution of the nonlinear random-feature Gram matrix $\frac{1}{n} Z^\top Z$ converges weakly to the deterministic spectral law of the Gaussian linearized surrogate $\frac{1}{n} (Z^{\mathrm{lin}})^\top Z^{\mathrm{lin}}$.

Let $X \in \mathbb{R}^{n \times d}$ and $\Theta \in \mathbb{R}^{N \times d}$ have independent mean-$0$, variance-$1$ entries that are i.i.d. standard Gaussian (Pennington–Worah Theorem 1) or i.i.d. sub-Gaussian obeying Benigni–Péché Equations (2.2)–(2.3), and let $\sigma : \mathbb{R} \to \mathbb{R}$ be a real-analytic centered activation obeying zero Gaussian mean (Equation (2.4)) and the derivative bound $\sup_{x \in [-A, A]} |\sigma^{(k)}(x)| \le C_\sigma A^{c_\sigma k}$ for $A > A_0$ and all $k \in \mathbb{N}$ (Equation (2.5)), with parameters $\mu_1 = \mathbb{E}[G\sigma(G)]$ and $\mu_*^2 = \mathbb{E}[\sigma(G)^2] - \mu_1^2 > 0$. Form $Z_{ij} = \sigma(\langle x_i, \theta_j \rangle / \sqrt{d})$.

In the proportional limit $N/d \to \psi_1 \in (0, \infty)$ and $n/d \to \psi_2 \in (0, \infty)$, the Stieltjes transform $m_n(z) = \frac{1}{N} \operatorname{Tr}\bigl((\frac{1}{n} Z^\top Z - z I_N)^{-1}\bigr)$ converges in probability for every $z \in \mathbb{C}_+$ to the deterministic Stieltjes transform $m(z)$ solving Pennington–Worah's quartic self-consistent equation (Benigni–Péché Theorems 2.2–2.3), which as shown by Péché (Theorem 1.4; Benigni–Péché Remark 2.4) is the Stieltjes transform of the limiting spectral distribution of the linear-plus-noise matrix $\frac{1}{n} (\mu_1 d^{-1/2} X \Theta^\top + \mu_* W)^\top (\mu_1 d^{-1/2} X \Theta^\top + \mu_* W)$.

## Depends on

- [Gaussian linearized random-feature model](gaussian-linearized-feature-model.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Proof depends on

- [Limiting spectral law for polynomial activations of growing degree](spectral-law-for-polynomial-activations-of-growing-degree.md)
- [Polynomial approximation of analytic activations in nonlinear random-feature matrices](polynomial-approximation-of-analytic-activations.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Expansion

The pages above split Benigni and Péché's proof, in their notation: $X \in \mathbb R^{n_0 \times m}$ is the data,
$W \in \mathbb R^{n_1 \times n_0}$ the weights, $M = \frac1m Y Y^*$ with $Y = f(W X / \sqrt{n_0})$, and
$n_0 / m \to \phi$, $n_0 / n_1 \to \psi$. In the statement's notation $d = n_0$, $N = n_1$, $n = m$,
$\psi_1 = 1/\psi$ and $\psi_2 = 1/\phi$; with unit variances, $\theta_2(f) = \mu_1^2$ (Gaussian integration by parts)
and $\theta_1(f) = \mu_1^2 + \mu_*^2$. The moment method gives the limiting law and its fixed-point equation for
polynomial activations, and a Taylor approximation passes to analytic ones. A good expansion still adds:

1. **The linear-plus-noise identification.** A page for Péché's Theorem 1.4 (p. 3 of the published note), which
   states that the limit is also the limiting empirical eigenvalue distribution of
   $\frac1m \bigl(\sqrt{\theta_2(f)}\, W X / \sqrt{n_0} + \sqrt{\theta_1(f) - \theta_2(f)}\, Z\bigr)
   \bigl(\sqrt{\theta_2(f)}\, W X / \sqrt{n_0} + \sqrt{\theta_1(f) - \theta_2(f)}\, Z\bigr)^*$ with $W$, $X$ and an
   independent standard Gaussian $Z$, which is the statement's matrix after transposition. Theorem 1.4 takes $W$ and
   $X$ Gaussian ("For ease, let W and X be Gaussian random matrices", Section 2, p. 4), so for the sub-Gaussian
   entries of the statement the page also needs that the limit of the linear part does not depend on the entries'
   distribution.
2. **The approximation step for every $c_\sigma$.** The approximation step chooses $\delta_1 \in (0, \frac12)$ with
   $(1 + c_\sigma)(\frac12 + \delta_1) < 1$ (Benigni–Péché, Section 4, equation (4.5)), which needs $c_\sigma < 1$; for
   $c_\sigma \ge 1$ the source's argument does not apply as written.

## Sources

- J. Pennington and P. Worah, *Nonlinear random matrix theory for deep learning*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2637–2646, Theorem 1. <https://proceedings.neurips.cc/paper_files/paper/2017/hash/0f3d014eead934bbdbacb62a01dc4831-Abstract.html>
- L. Benigni and S. Péché, *Eigenvalue distribution of some nonlinear models of random matrices*, Electronic Journal of Probability 26 (2021), Paper no. 150, 1–37 (arXiv:1904.03090v3, Equations (2.2)–(2.5), Theorems 2.2–2.3, and Remark 2.4). <https://doi.org/10.1214/21-EJP699>
- S. Péché, *A note on the Pennington–Worah distribution*, Electronic Communications in Probability 24 (2019), Paper no. 66, 1–7, Theorem 1.4 (p. 3) and Section 2 (p. 4). <https://doi.org/10.1214/19-ECP262>
