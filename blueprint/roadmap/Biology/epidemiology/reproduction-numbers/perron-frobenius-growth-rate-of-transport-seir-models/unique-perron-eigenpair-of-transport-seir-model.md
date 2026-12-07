# Unique Perron eigenpair of transport SEIR model

This page is about the linear early-phase transport PDE SEIR model with a constant contact intensity. It asks whether the model's solution semigroup has a positive eigenvector, what form that eigenvector takes, and whether the eigenvector and its growth rate are unique.

**Model.** Let $n_E(x,t)$ and $n_I(x,t)$ be the densities of exposed and infectious individuals who entered their compartment $x$ time units ago. The time spent in a compartment is the transport variable. Transition hazards $K_{E\to I}(x)$ and $K_{I\to R}(x)$ depend on that time, so delays need not be exponential. Exposure has a maximal duration $x_E^*$ and infectiousness a maximal duration $x_I^*$. The model covers the early, linear phase, when almost the whole population is susceptible. The contact intensity $\mu>0$ is constant, and $\psi(x)$ is the infectiousness profile. The model is

$$\begin{aligned}
&\partial_tn_E+\partial_xn_E+K_{E\to I}(x)\,n_E=0\ \ (0<x<x_E^*), && n_E(0,t)=\mu\int_0^{x_I^*}\psi(x)\,n_I(x,t)\,dx,\\
&\partial_tn_I+\partial_xn_I+K_{I\to R}(x)\,n_I=0\ \ (0<x<x_I^*), && n_I(0,t)=\int_0^{x_E^*}K_{E\to I}(x)\,n_E(x,t)\,dx+n_E(x_E^*,t).
\end{aligned}$$

Let $(S_t)_{t\ge0}$ be the solution semigroup on $L^1([0,x_E^*])\times L^1([0,x_I^*])$. The operator $S_t$ maps the state $n(\cdot,0)=(n_E(\cdot,0),n_I(\cdot,0))$ to the state $n(\cdot,t)$. The integral $\int_0^xK$ stands for $\int_0^xK(z)\,dz$.

**Assumption.** $K_{E\to I}$ on $[0,x_E^*]$ and $\psi,K_{I\to R}$ on $[0,x_I^*]$ are nonnegative, measurable and bounded. $\psi$ is not a.e. zero, and $x_I^*$ is the right end of the essential support of $\psi$.

**Proposition.** There is a pair $(\bar n,\lambda)$ with $\bar n=(\bar n_E,\bar n_I)$ continuous and positive and $\lambda\in\mathbb R$ such that $S_t\bar n=e^{\lambda t}\bar n$. Explicitly, $\bar n_E(x)=\bar n_E(0)\,e^{-\lambda x-\int_0^xK_{E\to I}}$ and $\bar n_I(x)=\bar n_I(0)\,e^{-\lambda x-\int_0^xK_{I\to R}}$. The two boundary conditions of the model, written for $\bar n$ in place of $n(\cdot,t)$, close the system. The eigenvalue is unique, and $\bar n$ is unique up to scaling.

## Expansion

Along characteristics, the eigenfunction equations are linear ODEs in $x$, which gives the exponential profiles. Substituting these profiles into the boundary conditions leaves a scalar equation $\mu\,\Psi(\lambda)\,G(\lambda)=1$. Here $G(\lambda)=\int_0^{x_E^*}K_{E\to I}(x)e^{-\lambda x-\int_0^xK_{E\to I}}\,dx+e^{-\lambda x_E^*-\int_0^{x_E^*}K_{E\to I}}$ is the Laplace transform of the exposure-duration law, and $\Psi(\lambda)=\int_0^{x_I^*}\psi(x)e^{-\lambda x-\int_0^xK_{I\to R}}\,dx$. The left side is continuous and strictly decreasing from $+\infty$ to $0$ in $\lambda$, so $\lambda$ exists and is unique. This is the Euler–Lotka equation of the two-stage renewal process. It gives $\lambda>0$ if and only if the reproduction number $\mu\Psi(0)G(0)$ exceeds $1$.

## Sources

- S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., "Understanding and monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of the Paris area", arXiv:2005.14186 (2020). <https://doi.org/10.48550/arXiv.2005.14186> — Proposition on the eigenproblem, subsection "A Perron-Frobenius Eigenproblem for Transport PDE".
