# Comparison bound for transport SEIR semigroup

This page is about how the solution semigroup of the linear early-phase transport PDE SEIR model acts on a state that lies between two positive multiples of the semigroup's eigenvector. It asks what bounds such a state obeys at all later times.

**Model.** Let $n_E(x,t)$ and $n_I(x,t)$ be the densities of exposed and infectious individuals who entered their compartment $x$ time units ago. The time spent in a compartment is the transport variable. Transition hazards $K_{E\to I}(x)$ and $K_{I\to R}(x)$ depend on that time, so delays need not be exponential. Exposure has a maximal duration $x_E^*$ and infectiousness a maximal duration $x_I^*$. The model covers the early, linear phase, when almost the whole population is susceptible. The contact intensity $\mu>0$ is constant, and $\psi(x)$ is the infectiousness profile. The model is

$$\begin{aligned}
&\partial_tn_E+\partial_xn_E+K_{E\to I}(x)\,n_E=0\ \ (0<x<x_E^*), && n_E(0,t)=\mu\int_0^{x_I^*}\psi(x)\,n_I(x,t)\,dx,\\
&\partial_tn_I+\partial_xn_I+K_{I\to R}(x)\,n_I=0\ \ (0<x<x_I^*), && n_I(0,t)=\int_0^{x_E^*}K_{E\to I}(x)\,n_E(x,t)\,dx+n_E(x_E^*,t).
\end{aligned}$$

Let $(S_t)_{t\ge0}$ be the solution semigroup on $L^1([0,x_E^*])\times L^1([0,x_I^*])$. The operator $S_t$ maps the state $n(\cdot,0)=(n_E(\cdot,0),n_I(\cdot,0))$ to the state $n(\cdot,t)$. An inequality between two pairs of functions holds when it holds for each component at every point. Let $\bar n=(\bar n_E,\bar n_I)$ be a nonnegative eigenvector of the semigroup with eigenvalue $\lambda\in\mathbb R$, that is, $S_t\bar n=e^{\lambda t}\bar n$ for all $t\ge0$. Let $w=(w_E,w_I)$ with $w_E\in L^1([0,x_E^*])$ and $w_I\in L^1([0,x_I^*])$.

**Lemma.** If $\alpha\bar n\le w\le\beta\bar n$ for some $\alpha,\beta>0$, then $\alpha e^{\lambda t}\bar n\le S_tw\le\beta e^{\lambda t}\bar n$ for all $t\ge0$.

## Expansion

The comparison bound follows because $S_t$ is linear and order-preserving, together with $S_t\bar n=e^{\lambda t}\bar n$.

## Sources

- S. Gaubert, M. Akian, X. Allamigeon, M. Boyet et al., "Understanding and monitoring the evolution of the Covid-19 epidemic from medical emergency calls: the example of the Paris area", arXiv:2005.14186 (2020). <https://doi.org/10.48550/arXiv.2005.14186> — Lemma on comparison with the eigenvector, subsection "A Perron-Frobenius Eigenproblem for Transport PDE".
