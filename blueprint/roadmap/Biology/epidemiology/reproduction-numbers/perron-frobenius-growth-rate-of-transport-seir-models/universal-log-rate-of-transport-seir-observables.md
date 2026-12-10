# Universal log-rate of transport SEIR observables

This page is about epidemic observables, such as daily emergency calls or hospital admissions, in the linear early-phase transport PDE SEIR model. It asks at what exponential rate these observables grow, and whether that rate depends on the observable.

**Model.** Let $n_E(x,t)$ and $n_I(x,t)$ be the densities of exposed and infectious individuals who entered their compartment $x$ time units ago. The time spent in a compartment is the transport variable. Transition hazards $K_{E\to I}(x)$ and $K_{I\to R}(x)$ depend on that time, so delays need not be exponential. Exposure has a maximal duration $x_E^*$ and infectiousness a maximal duration $x_I^*$. The model covers the early, linear phase, when almost the whole population is susceptible. The contact intensity $\mu>0$ is constant, and $\psi(x)$ is the infectiousness profile. The model is

$$\begin{aligned}
&\partial_tn_E+\partial_xn_E+K_{E\to I}(x)\,n_E=0\ \ (0<x<x_E^*), && n_E(0,t)=\mu\int_0^{x_I^*}\psi(x)\,n_I(x,t)\,dx,\\
&\partial_tn_I+\partial_xn_I+K_{I\to R}(x)\,n_I=0\ \ (0<x<x_I^*), && n_I(0,t)=\int_0^{x_E^*}K_{E\to I}(x)\,n_E(x,t)\,dx+n_E(x_E^*,t).
\end{aligned}$$

Let $(S_t)_{t\ge0}$ be the solution semigroup on $L^1([0,x_E^*])\times L^1([0,x_I^*])$. The operator $S_t$ maps the state $n(\cdot,0)=(n_E(\cdot,0),n_I(\cdot,0))$ to the state $n(\cdot,t)$. An inequality between two pairs of functions holds when it holds for each component at every point.

An **epidemic observable** is a continuous linear form applied to the state. The infectious density $n_I(\cdot,t)$ is taken to be a continuous function on $[0,x_I^*]$, and an observable is any $Y_\kappa(t)=\int_0^{x_I^*}n_I(x,t)\,d\kappa(x)$ with $\kappa$ a finite, nonnegative, nonzero Borel measure on $[0,x_I^*]$.

**Assumption.** $K_{E\to I}$ on $[0,x_E^*]$ and $\psi,K_{I\to R}$ on $[0,x_I^*]$ are nonnegative, measurable and bounded. $\psi$ is not a.e. zero, and $x_I^*$ is the right end of the essential support of $\psi$.

Let $(\bar n,\lambda)$ be the Perron–Frobenius eigenpair of the semigroup. Here $\bar n=(\bar n_E,\bar n_I)$ is continuous and positive, $\lambda\in\mathbb R$, and $S_t\bar n=e^{\lambda t}\bar n$ for all $t\ge0$.

**Proposition.** If at some time $T>0$ the state is comparable to $\bar n$, that is $\alpha\bar n\le n(\cdot,T)\le\beta\bar n$ for some $\alpha,\beta>0$, then for every observable $Y_\kappa$ the function $t\mapsto\log Y_\kappa(t)-\lambda t$ stays bounded. In particular

$$\lim_{t\to\infty}\frac1t\log Y_\kappa(t)=\lambda .$$

## Expansion

The comparison bound $\alpha e^{\lambda (t-T)}\bar n\le n(\cdot,t)\le\beta e^{\lambda (t-T)}\bar n$ for $t\ge T$ follows because $S_t$ is linear and order-preserving. Applying the positive linear form $\varphi(n)=\int_0^{x_I^*}n_I(x)\,d\kappa(x)$ then bounds $Y_\kappa(t)$ between constant multiples of $e^{\lambda t}$. These multiples are finite and positive, because $\kappa$ is finite and nonzero and $\bar n_I$ is continuous and positive on $[0,x_I^*]$.

## Sources

- S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., "Understanding and monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of the Paris area", arXiv:2005.14186 (2020). <https://doi.org/10.48550/arXiv.2005.14186> — Proposition on universality, subsection "Universality of the log-rate of epidemic observables".
