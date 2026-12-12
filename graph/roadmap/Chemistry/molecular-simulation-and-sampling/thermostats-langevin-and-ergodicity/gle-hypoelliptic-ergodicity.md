# Hypoellipticity and Ergodicity of the Markovian Generalized Langevin Equation

When the memory kernel of the generalized Langevin equation is a finite sum of exponentials, its Markovian extension with auxiliary Ornstein-Uhlenbeck variables is hypoelliptic, has a unique invariant measure with canonical $(q,p)$-marginal, and converges to it exponentially fast.

Let $d \ge 1$, $m \ge 1$, $\beta > 0$, and constants $\lambda_j \ne 0$ and $\alpha_j > 0$ for $j = 1,\dots,m$. Let the configuration space $\mathcal{X}$ be either the torus $\mathbb{T}^d$ (periodic case) or $\mathbb{R}^d$ (confining case), and let $V \in C^\infty(\mathcal{X})$. In the confining case assume $\int e^{-\beta V} dq < \infty$, that $e^{-\beta V}dq$ satisfies a Poincare inequality, and that $|\nabla^2 V(q)| \le c(1 + |\nabla V(q)|)$ for some $c > 0$ and all $q$. The quasi-Markovian GLE for $(q, p, z_1, \dots, z_m) \in \mathcal{X} \times \mathbb{R}^d \times (\mathbb{R}^d)^m$ is

$$
dq = p\, dt, \qquad dp = -\nabla V(q)\, dt + \sum_{j=1}^m \lambda_j z_j \, dt, \qquad dz_j = -\lambda_j p\, dt - \alpha_j z_j\, dt + \sqrt{2\alpha_j/\beta}\, dW_j,
$$

with independent standard $d$-dimensional Brownian motions $W_j$. If $z_j(0)$ are independent $N(0, \beta^{-1} I_d)$ variables independent of the $W_j$, eliminating the $z_j$ gives the generalized Langevin equation

$$
\ddot q(t) = -\nabla V(q(t)) - \int_0^t K(t-s)\, \dot q(s)\, ds + F(t), \qquad K(t) = \sum_{j=1}^m \lambda_j^2 e^{-\alpha_j t},
$$

where $F$ is a stationary centered Gaussian process with $\mathbb{E}[F(t) \otimes F(s)] = \beta^{-1} K(|t-s|)\, I_d$.

Let $\mu$ be the probability measure proportional to $\exp\left(-\beta\left(V(q) + \frac{1}{2}|p|^2 + \frac{1}{2}\sum_j |z_j|^2\right)\right)$. Then:

1. the generator satisfies Hormander's bracket condition at every point, so transition probabilities have smooth densities;
2. $\mu$ is the unique invariant probability measure, and its $(q,p)$-marginal is proportional to $e^{-\beta(V(q) + |p|^2/2)}$;
3. there are $C \ge 1$ and $\lambda > 0$ such that the Markov semigroup $P_t$ satisfies $\|P_t h - \int h\, d\mu\|_{H^1(\mu)} \le C e^{-\lambda t}\|h - \int h \, d\mu\|_{H^1(\mu)}$ for all $h \in H^1(\mu)$ and $t \ge 0$;
4. (white-noise limit) replacing $\lambda_j$ by $\lambda_j/\varepsilon$ and $\alpha_j$ by $\alpha_j/\varepsilon^2$ with fixed initial data $(q(0),p(0))$, the process $(q^\varepsilon, p^\varepsilon)$ converges in law on $C([0,T]; \mathcal{X}\times\mathbb{R}^d)$, for every $T > 0$, as $\varepsilon \to 0$, to the Langevin dynamics $dq = p\,dt$, $dp = -\nabla V(q)\,dt - \gamma p\,dt + \sqrt{2\gamma/\beta}\,dW$ with $\gamma = \sum_j \lambda_j^2/\alpha_j$.

## Context

Generalized Langevin equations with memory model coarse-grained and colored-noise thermostats in chemistry. The finite-exponential (Prony) representation makes them Markovian, and this theorem guarantees that such thermostats sample the canonical ensemble with exponential convergence.

## Depends on

None.

## Proof depends on

- [Villani Hypocoercivity for the Kinetic Fokker-Planck Equation](villani-hypocoercivity-kinetic-fp.md)

## Expansion

The fluctuation-dissipation identity follows by solving the linear $z_j$ equations by variation of constants. Invariance of $\mu$ is checked by splitting the generator into a part antisymmetric in $L^2(\mu)$ (Hamiltonian transport plus the $\lambda_j$ couplings) and Ornstein-Uhlenbeck parts in each $z_j$ whose invariant law is $N(0,\beta^{-1}I_d)$. Hormander's condition follows from $[\partial_{z_j}, X_0] = \lambda_j\partial_p - \alpha_j\partial_{z_j}$ and $[\partial_p, X_0] = \partial_q + \dots$, where $X_0$ is the drift; uniqueness then follows from a support-theorem controllability argument. Exponential convergence comes from Villani's abstract hypocoercivity theorem applied with the iterated commutators as auxiliary operators, and the white-noise limit from a perturbation (averaging) argument for the fast Ornstein-Uhlenbeck variables. Prerequisites include Hormander's theorem, the support theorem, abstract hypocoercivity with several commutator levels, and weak convergence of diffusions with fast variables.

## Sources

- [M. Ottobre, G. A. Pavliotis, Asymptotic analysis for the generalized Langevin equation, Nonlinearity 24 (2011) 1629-1653](https://doi.org/10.1088/0951-7715/24/5/013)
