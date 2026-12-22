# Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection

The statement attributed to R. Temam (not read; unverified) describes two closures of the same divergence-free test fields.

Let $n \in \{2,3\}$ and let $U \subseteq \mathbb{R}^n$ be a bounded open set with Lipschitz boundary. Neither connectedness nor nonemptiness is required. Write $X = L^2(U;\mathbb{R}^n)$ and $Y = L^2(U;\mathbb{R}^{n\times n})$, identifying fields equal almost everywhere on $U$. The smooth divergence-free test fields are

$$
\mathcal{V} = \bigl\{ \varphi \in C_c^\infty(U; \mathbb{R}^n) : \operatorname{div} \varphi = 0 \text{ in } U \bigr\}.
$$

The first claim is that the closed linear span $H$ of $\mathcal{V}$ in $X$ equals $\overline{\mathcal{V}}^{\,X}$. It is a Hilbert space with inner product $(u,v)_H = \int_U u\cdot v\,dx$. The Helmholtz–Leray projection $\mathbb{P}: X \to H$ is the orthogonal projection: $u-\mathbb{P}u \in H^\perp$ for every $u\in X$. The orthogonal decomposition $X = H \oplus H^\perp$ is given by

$$
\begin{aligned}
H &= \{u \in X : \operatorname{div} u = 0,\ u\cdot\nu|_{\partial U} = 0\},\\
H^\perp &= \{\nabla q : q \in H^1(U)\}.
\end{aligned}
$$

Here derivatives are weak and $q$ has no prescribed normalization. For a divergence-free field the vanishing normal trace in $H^{-1/2}(\partial U)$, with $\nu$ the outward unit normal, is expressed by $\int_U u\cdot\nabla\psi\,dx = 0$ for every $\psi\in C_c^\infty(\mathbb{R}^n)$, not just tests supported in $U$.

The second claim concerns the no-slip space, where $H^1_0$ means the componentwise $H^1$ closure of smooth compactly supported functions:

$$
V = \overline{\mathcal{V}}^{\,H^1_0(U;\mathbb{R}^n)}
  = \{u \in H^1_0(U;\mathbb{R}^n) : \operatorname{div} u = 0\}.
$$

It is Hilbert for the inner product $((u,v))_V = \int_U \nabla u : \nabla v\,dx$, where the colon denotes the Frobenius product and $(\nabla u)_{ij}=\partial_j u_i$. More precisely, there is a closed subspace $G$ of $Y$ and a bounded injective linear map $J:G\to X$ with range $V$ and $\nabla(Jg)=g$ for every $g\in G$. This realizes $V$ isometrically by its gradients, with the closure taken in both velocity and gradient:

$$
\{(Jg,g):g\in G\}
= \overline{\{(\varphi,\nabla\varphi):\varphi\in\mathcal{V}\}}^{\,X\times Y}.
$$

## Sources

- [R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001](https://doi.org/10.1090/chel/343), Chapter I, Section 1.4, Theorems 1.4, 1.5, and 1.6, pp. 15–19 (not read; unverified).
