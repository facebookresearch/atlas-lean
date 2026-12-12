# Coarea Formula Representation of the Mean Force

For a collective variable with non-vanishing gradient, the derivative of the free-energy profile equals the conditional expectation, at a fixed value of the variable, of an explicit local mean force built from the potential gradient and a divergence term.

Let $D$ be $\mathbb{R}^n$ or a flat torus, $\beta>0$, $V\in C^1(D)$ and $\xi\in C^2(D;\mathbb{R})$. Let $I\subset\mathbb{R}$ be an open interval such that $\nabla\xi\neq0$ on $\xi^{-1}(I)$ and $\xi^{-1}(J)$ is compact for every compact $J\subset I$. For $z\in I$ let $\Sigma_z=\xi^{-1}(z)$ with Euclidean surface measure $\sigma_z$, and define the free energy and the conditional measure

$$
A(z)=-\beta^{-1}\log\int_{\Sigma_z}\frac{e^{-\beta V}}{|\nabla\xi|}\,d\sigma_z,\qquad \mu_z(dq)=\frac{e^{-\beta V(q)}|\nabla\xi(q)|^{-1}\,\sigma_z(dq)}{\int_{\Sigma_z}e^{-\beta V}|\nabla\xi|^{-1}\,d\sigma_z}.
$$

On $\xi^{-1}(I)$ define the local mean force

$$
f=\frac{\nabla V\cdot\nabla\xi}{|\nabla\xi|^2}-\beta^{-1}\operatorname{div}\left(\frac{\nabla\xi}{|\nabla\xi|^2}\right).
$$

Then $A\in C^1(I)$ and $A'(z)=\int_{\Sigma_z}f\,d\mu_z$ for every $z\in I$. If in addition $\int_De^{-\beta V}dq < \infty$, then by the coarea formula $e^{-\beta A}$ is, up to a constant factor, the density on $I$ of the law of $\xi(q)$ under $\mu(dq)\propto e^{-\beta V(q)}dq$, and $\mu_z$ is the conditional law of $q$ given $\xi(q)=z$, so that $A'(z)=\mathbb{E}_\mu[f(q)\mid\xi(q)=z]$.

## Context

This identity is the mathematical basis of thermodynamic integration along reaction coordinates and of adaptive biasing force methods: the free-energy profile, a marginal quantity, has a derivative that is an ordinary conditional average of a computable function of configuration.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a test function $\varphi\in C^\infty_c(I)$ the coarea formula gives $\int_I\varphi'(z)e^{-\beta A(z)}dz=\int_D\varphi'(\xi)e^{-\beta V}dq$. Writing $\varphi'(\xi)=\nabla(\varphi\circ\xi)\cdot\nabla\xi/|\nabla\xi|^2$ and integrating by parts (no boundary terms, since $\varphi\circ\xi$ has compact support in $\xi^{-1}(I)$) gives $\int_D\varphi(\xi)\,\beta f\,e^{-\beta V}dq=\beta\int_I\varphi(z)\big(\int f\,d\mu_z\big)e^{-\beta A(z)}dz$. Hence $(e^{-\beta A})'=-\beta\big(\int f\,d\mu_z\big)e^{-\beta A}$ in the distributional sense; continuity in $z$ of $z\mapsto\int_{\Sigma_z}g\,|\nabla\xi|^{-1}d\sigma_z$ for continuous $g$, from the flow of $\nabla\xi/|\nabla\xi|^2$, upgrades this to a classical derivative. The prerequisites are the coarea formula, the divergence theorem with compactly supported fields, the local flow of a $C^1$ vector field mapping level sets to level sets, and the fact that a continuous distributional derivative is classical.

## Sources

- T. Lelievre, M. Rousset, G. Stoltz, Free Energy Computations: A Mathematical Perspective, Imperial College Press (2010). [doi:10.1142/p579](https://doi.org/10.1142/p579)
- W. K. den Otter, Thermodynamic integration of the free energy along a reaction coordinate in Cartesian coordinates, J. Chem. Phys. 112 (2000) 7283-7292. [doi:10.1063/1.481329](https://doi.org/10.1063/1.481329)
