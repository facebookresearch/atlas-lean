# Endemic equilibrium exists uniquely iff R0 > 1 and is locally stable in the multigroup Bailey–Dietz model

This page concerns the equilibria of the reduced multigroup Bailey–Dietz host–vector model with a strongly connected contact network. It asks when an equilibrium with all components positive exists, whether it is unique, and how solutions behave near it.

**Model.** For groups $i = 1, \dots, n$ let host group $i$ have $S_{h,i}, I_{h,i}, R_{h,i}$ with recruitment $\Lambda_{h,i}$, death $\mu_{h,i}$ and recovery $\gamma_{h,i}$, and let vector group $i$ have $S_{v,i}, I_{v,i}$ with recruitment $\Lambda_{v,i}$ and death $\mu_{v,i}$:

$$
\begin{aligned}
\dot S_{h,i} &= \Lambda_{h,i} - S_{h,i}\sum_{j=1}^nL_{ij}(N_h,N_v)I_{v,j} - \mu_{h,i}S_{h,i}, \\
\dot I_{h,i} &= S_{h,i}\sum_{j=1}^nL_{ij}(N_h,N_v)I_{v,j} - (\gamma_{h,i}+\mu_{h,i})I_{h,i}, \\
\dot R_{h,i} &= \gamma_{h,i}I_{h,i} - \mu_{h,i}R_{h,i}, \\
\dot S_{v,i} &= \Lambda_{v,i} - S_{v,i}\sum_{j=1}^nM_{ij}(N_h,N_v)I_{h,j} - \mu_{v,i}S_{v,i}, \\
\dot I_{v,i} &= S_{v,i}\sum_{j=1}^nM_{ij}(N_h,N_v)I_{h,j} - \mu_{v,i}I_{v,i},
\end{aligned}
$$

where $N_h$ and $N_v$ are the vectors of total group populations $N_{h,i} = S_{h,i}+I_{h,i}+R_{h,i}$ and $N_{v,i} = S_{v,i}+I_{v,i}$. The contact functions $L_{ij}, M_{ij}$ are smooth and positive for positive population vectors, so many force-of-infection forms are covered (mass action, frequency dependence, residence-time mixing). Total populations converge to $\bar N_{h,i} = \Lambda_{h,i}/\mu_{h,i}$ and $\bar N_{v,i} = \Lambda_{v,i}/\mu_{v,i}$. On this limit set the dynamics reduce to

$$
\dot S_h = \Lambda_h - \mathrm{diag}(S_h)LI_v - \mathrm{diag}(\mu_h)S_h, \quad \dot I_h = \mathrm{diag}(S_h)LI_v - \mathrm{diag}(\mu_h+\gamma_h)I_h, \quad \dot I_v = \mathrm{diag}(\bar N_v - I_v)MI_h - \mathrm{diag}(\mu_v)I_v,
$$

with $L = L(\bar N_h, \bar N_v)$ and $M = M(\bar N_h, \bar N_v)$ constant. Here $S_h, I_h, I_v, \Lambda_h, \mu_h, \gamma_h, \mu_v, \bar N_h, \bar N_v$ are the vectors in $\mathbb{R}^n$ with components $S_{h,i}, I_{h,i}, I_{v,i}, \Lambda_{h,i}, \mu_{h,i}, \gamma_{h,i}, \mu_{v,i}, \bar N_{h,i}, \bar N_{v,i}$. The matrices $L$ and $M$ are the $n \times n$ matrices with entries $L_{ij}(\bar N_h, \bar N_v)$ and $M_{ij}(\bar N_h, \bar N_v)$. For $x \in \mathbb{R}^n$, $\mathrm{diag}(x)$ is the $n \times n$ diagonal matrix with main diagonal $x$.

**Equilibria.** The disease-free equilibrium of the reduced system is $(S_h, I_h, I_v) = (\bar N_h, 0, 0)$. An endemic equilibrium is an equilibrium of the reduced system other than the disease-free one.

**Contact network.** A nonnegative square matrix is irreducible when its directed graph, with an edge from $j$ to $i$ for each nonzero entry in row $i$ and column $j$, is strongly connected. The host–vector contact network is the directed graph of $\begin{pmatrix}0 & L\\ M & 0\end{pmatrix}$.

**Basic reproduction number.** With $\rho$ the spectral radius,

$$
\mathcal{R}_0 = \rho\begin{pmatrix} 0 & \mathrm{diag}(\mu_h+\gamma_h)^{-1}\mathrm{diag}(\bar N_h)L \\ \mathrm{diag}(\mu_v)^{-1}\mathrm{diag}(\bar N_v)M & 0\end{pmatrix}.
$$

**Theorem.** Assume the host–vector contact network $\begin{pmatrix}0 & L\\ M & 0\end{pmatrix}$ is irreducible. For the reduced system the following holds. There is a unique endemic equilibrium, with all components positive, if and only if $\mathcal{R}_0 > 1$; when it exists it is locally asymptotically stable.

## Depends on

- [Irreducibility of the bipartite host–vector contact network](irreducibility-of-the-bipartite-host-vector-contact-network.md)
- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Irreducibility of the bipartite host–vector contact network](irreducibility-of-the-bipartite-host-vector-contact-network.md)
- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

Existence and uniqueness of the endemic equilibrium follow from writing the equilibrium condition as a fixed point of a monotone, strictly sublinear, bounded map on $\mathbb{R}^n_{\ge 0}$ with irreducible derivative at $0$. Such a map has a positive fixed point exactly when the spectral radius of its derivative exceeds $1$, and then only one (Hethcote–Thieme fixed-point lemma). Equilibria are therefore exactly the disease-free state and, above threshold, one endemic state, for any contact functions and any strongly connected bipartite contact structure. For the full model, which is triangular with the total populations converging, the standard result on triangular systems (a globally stable equilibrium of the limiting subsystem, together with forward-bounded trajectories, gives global stability of the full system) is the tool for lifting these conclusions.

## Sources

- Abderrahman Iggidr, Gauthier Sallet and Max O. Souza, "On the dynamics of a class of multi-group models for vector-borne diseases", arXiv:1409.1470 (2014), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.1409.1470>. Published version: Journal of Mathematical Analysis and Applications 441(2) (2016), 723–743, <https://doi.org/10.1016/j.jmaa.2016.04.003>; the locator above refers to the arXiv version.
