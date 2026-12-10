# Exponentially small extinction rate from the QSD

This page concerns a multitype birth-and-death process with scale parameter $K$, started from its quasi-stationary distribution. It asks how the exponential rate of extinction, and so the mean time to extinction, depends on $K$.

**Model.** Let $\mathbf{B}, \mathbf{D} : \mathbb{R}_+^d \to \mathbb{R}_+^d$ be vector fields and $K > 0$ a scale parameter. The $d$-type birth-and-death process $\mathbf{N}^K(t) \in \mathbb{Z}_+^d$ jumps from $\mathbf{n}$ to $\mathbf{n} + \mathbf{e}_j$ at rate $K B_j(\mathbf{n}/K)$ and to $\mathbf{n} - \mathbf{e}_j$ at rate $K D_j(\mathbf{n}/K)$, where $\mathbf{e}_j$ is the $j$-th unit vector of $\mathbb{Z}^d$.

**Hypotheses.** (H0) $\mathbf{B}, \mathbf{D}$ are locally Lipschitz with nonnegative components; (H1) $\mathbf{B}(\mathbf{x}) = 0 \iff \mathbf{D}(\mathbf{x}) = 0 \iff \mathbf{x} = 0$, and $0$ is linearly unstable for $\mathbf{B} - \mathbf{D}$; (H2) there is an interior fixed point $\mathbf{x}^* \in \operatorname{int}\mathbb{R}_+^d$ of $\mathbf{B} - \mathbf{D}$, that is $\mathbf{B}(\mathbf{x}^*) = \mathbf{D}(\mathbf{x}^*)$; (H3) for some $\beta > 0$ and $R > \|\mathbf{x}^*\|$, $\langle \mathbf{B}(\mathbf{x}) - \mathbf{D}(\mathbf{x}), \mathbf{x} - \mathbf{x}^* \rangle \le -\beta \|\mathbf{x}\| \|\mathbf{x} - \mathbf{x}^*\|^2$ for $\|\mathbf{x}\| < R$, where $\|\cdot\|$ is the Euclidean norm and $\langle \cdot, \cdot \rangle$ the scalar product; (H4) for some $L\in(0,R)$, $\sum_j x^*_j < L$ and $\mathcal{B}\big(\mathbf{x}^*, \tfrac12\min_j x^*_j\big) \subset \{\mathbf{y}\in\mathbb{R}^d_+ : |\mathbf{y}| \le L\} \subset \mathcal{B}(0,R)$, where $|\cdot|$ is the $\ell^1$ norm and $\mathcal{B}(\mathbf{x},r)$ the Euclidean ball of radius $r$ centred at $\mathbf{x}$; (H5) $\sup_{s > L} B_{\max}(s)/D_{\min}(s) < 1/2$, where $B_{\max}(s) = \sup_{|\mathbf{x}| = s} \sum_j B_j(\mathbf{x})$ and $D_{\min}(s) = \inf_{|\mathbf{x}| = s} \sum_j D_j(\mathbf{x})$; (H6) $D_{\min}$ is eventually monotone with $\int_1^\infty ds/D_{\min}(s) < \infty$; (H7) $\inf_{\mathbf{x}} \min_j D_j(\mathbf{x})/\max_\ell x_\ell > 0$; (H8) $\min_j \partial_{x_j} B_j(0) > 0$. Under these hypotheses $\mathbf{N}^K$ is absorbed at $0$ almost surely. Write $T_0$ for the absorption time, $\mathcal{D} = \mathbb{Z}_+^d \setminus \{0\}$, and $\mathbb{P}_\mu$ for the law of $\mathbf{N}^K$ started from an initial law $\mu$.

**QSD and extinction rate.** For $K$ large, $\nu_K$ denotes the unique quasi-stationary distribution (QSD) of $\mathbf{N}^K$, that is the unique probability measure $\nu$ on $\mathcal{D}$ with $\mathbb{P}_\nu(\mathbf{N}^K(t) \in \cdot \mid t < T_0) = \nu$ for all $t \ge 0$. Its exponential rate of extinction $\lambda_0(K) > 0$ is the number with $\mathbb{P}_{\nu_K}(T_0 > t) = e^{-\lambda_0(K) t}$ for all $t \ge 0$, so the mean extinction time starting from $\nu_K$ is $1/\lambda_0(K)$.

**Theorem.** There are $K_0$ and $d_1 > d_2 > 0$ with $e^{-d_1 K} \le \lambda_0(K) \le e^{-d_2 K}$ for $K > K_0$; starting from the QSD the mean extinction time $1/\lambda_0(K)$ is exponentially large in $K$.

## Expansion

The source proves both bounds on $\lambda_0(K)$ directly (the upper bound alone would also follow from large-deviation asymptotics for jump processes).

## Sources

- J.-R. Chazottes, P. Collet, S. Méléard, "On time scales and quasi-stationary distributions for multitype birth-and-death processes", arXiv:1702.05369 (2017): Theorem 3.2. <https://doi.org/10.48550/arXiv.1702.05369> Published version: Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 55 (2019) 2249–2294, <https://doi.org/10.1214/18-aihp948>.
