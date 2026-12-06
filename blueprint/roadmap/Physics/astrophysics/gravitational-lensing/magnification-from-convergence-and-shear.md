# Magnification of a thin gravitational lens from its convergence and shear

For a thin lens with lensing potential $\psi$, the Jacobian of the lens map $\beta = \theta - \nabla\psi(\theta)$ has eigenvalues $1 - \kappa \pm |\gamma|$, so the magnification of an image is $1/((1 - \kappa)^2 - |\gamma|^2)$; in weak lensing it is $1 + 2\kappa$ to first order.

Let $U \subseteq \mathbb R^2$ be open and $\psi \in C^2(U)$, and let the lens map be $\beta(\theta) = \theta - \nabla\psi(\theta)$, sending image-plane angles $\theta$ to source-plane angles. Define the convergence and the shear

$$\kappa = \tfrac12(\psi_{11} + \psi_{22}), \qquad \gamma_1 = \tfrac12(\psi_{11} - \psi_{22}), \qquad \gamma_2 = \psi_{12}, \qquad |\gamma| = \sqrt{\gamma_1^2 + \gamma_2^2} .$$

Then the Jacobian $A = D\beta$ is

$$A = \begin{pmatrix} 1 - \kappa - \gamma_1 & -\gamma_2 \\ -\gamma_2 & 1 - \kappa + \gamma_1 \end{pmatrix},$$

with eigenvalues $1 - \kappa - |\gamma|$ and $1 - \kappa + |\gamma|$ and determinant $\det A = (1 - \kappa)^2 - |\gamma|^2$. At every $\theta_0 \in U$ with $\det A(\theta_0) \ne 0$, the map $\beta$ is a local diffeomorphism and

$$\lim_{r \to 0}\frac{\operatorname{area}\big(B(\theta_0, r)\big)}{\operatorname{area}\big(\beta(B(\theta_0, r))\big)} = |\mu(\theta_0)|, \qquad \mu = \frac{1}{\det A} = \frac{1}{(1 - \kappa)^2 - |\gamma|^2},$$

the sign of $\mu$ being the parity of the image. If $|\kappa| + |\gamma| \le \epsilon < \tfrac12$, then $\mu = 1 + 2\kappa + O(\epsilon^2)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

$A = I - \operatorname{Hess}\psi$, and writing the Hessian as $\kappa I + \begin{pmatrix}\gamma_1 & \gamma_2\\ \gamma_2 & -\gamma_1\end{pmatrix}$ gives the matrix and its eigenvalues, since the traceless symmetric part has eigenvalues $\pm|\gamma|$. The area limit is the change-of-variables formula with the inverse function theorem. For the weak-lensing expansion, $(1 - \kappa)^2 - |\gamma|^2 = 1 - 2\kappa + O(\epsilon^2)$. For a lens of surface density $\Sigma$, Poisson's equation $\nabla^2\psi = 2\Sigma/\Sigma_{\mathrm{cr}}$ identifies $\kappa$ with $\Sigma/\Sigma_{\mathrm{cr}}$.

## Sources

- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, [arXiv:astro-ph/9606001v2](https://arxiv.org/abs/astro-ph/9606001v2), 1997, Section 3.2, Eqs. (51)–(60).
