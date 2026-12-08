# Global stability of the endemic equilibrium when R0 > 1 in the multigroup Bailey–Dietz model

This page concerns the long-term behaviour of the reduced multigroup Bailey–Dietz host–vector model with a strongly connected contact network above threshold. It asks whether solutions that start with every component positive in the feasible region converge to the endemic equilibrium, and not only solutions that start near it.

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

**Feasible region.** The feasible region of the reduced system is $\Omega = \{(S_h, I_h, I_v) \in \mathbb{R}^{3n} : 0 \le S_h,\ 0 \le I_h,\ S_h + I_h \le \bar N_h,\ 0 \le I_v \le \bar N_v\}$, with inequalities between vectors taken componentwise; it is compact and positively invariant. Its interior $\mathring\Omega$ is the set of states in $\Omega$ where all these inequalities are strict, so every component of $S_h$, $I_h$ and $I_v$ is positive.

**Equilibria.** The disease-free equilibrium of the reduced system is $(S_h, I_h, I_v) = (\bar N_h, 0, 0)$; it lies on the boundary of $\Omega$. The endemic equilibrium is the unique equilibrium of the reduced system other than the disease-free one, with all components positive; it exists when $\mathcal{R}_0 > 1$ ([Endemic equilibrium exists uniquely iff R0 > 1 and is locally stable in the multigroup Bailey–Dietz model](endemic-equilibrium-exists-uniquely-iff-r0-1-and.md)). An equilibrium is globally asymptotically stable on $\mathring\Omega$ when it is locally asymptotically stable and every solution starting in $\mathring\Omega$ converges to it.

**Contact network.** A nonnegative square matrix is irreducible when its directed graph, with an edge from $j$ to $i$ for each nonzero entry in row $i$ and column $j$, is strongly connected. The host–vector contact network is the directed graph of $\begin{pmatrix}0 & L\\ M & 0\end{pmatrix}$.

**Basic reproduction number.** With $\rho$ the spectral radius,

$$
\mathcal{R}_0 = \rho\begin{pmatrix} 0 & \mathrm{diag}(\mu_h+\gamma_h)^{-1}\mathrm{diag}(\bar N_h)L \\ \mathrm{diag}(\mu_v)^{-1}\mathrm{diag}(\bar N_v)M & 0\end{pmatrix}.
$$

**Theorem.** Assume the host–vector contact network $\begin{pmatrix}0 & L\\ M & 0\end{pmatrix}$ is irreducible. For the reduced system the following holds. If $\mathcal{R}_0 > 1$, the endemic equilibrium is globally asymptotically stable on the interior $\mathring\Omega$ of the feasible region.

## Depends on

- [Irreducibility of the bipartite host–vector contact network](irreducibility-of-the-bipartite-host-vector-contact-network.md)
- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Endemic equilibrium exists uniquely iff R0 > 1 and is locally stable in the multigroup Bailey–Dietz model](endemic-equilibrium-exists-uniquely-iff-r0-1-and.md)

## Proof depends on

- [Irreducibility of the bipartite host–vector contact network](irreducibility-of-the-bipartite-host-vector-contact-network.md)
- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Endemic equilibrium exists uniquely iff R0 > 1 and is locally stable in the multigroup Bailey–Dietz model](endemic-equilibrium-exists-uniquely-iff-r0-1-and.md)

## Expansion

For the endemic equilibrium a Volterra-type function $\sum_i c_i(x_i - \bar x_i\log x_i)$ is used, with weights that make the cross terms cancel: they are the spanning-tree sums of the transitive contact multigraph with edges $L_{ik}M_{kj} \neq 0$, i.e. the kernel of its graph Laplacian (Kirchhoff's matrix-tree theorem). For the full model, which is triangular with the total populations converging, the standard result on triangular systems (a globally stable equilibrium of the limiting subsystem, together with forward-bounded trajectories, gives global stability of the full system) is the tool for lifting these conclusions.

## Sources

- Abderrahman Iggidr, Gauthier Sallet and Max O. Souza, "On the dynamics of a class of multi-group models for vector-borne diseases", arXiv:1409.1470 (2014), Section 4, Theorem 4.2, <https://doi.org/10.48550/arXiv.1409.1470>. Published version: Journal of Mathematical Analysis and Applications 441(2) (2016), 723–743, <https://doi.org/10.1016/j.jmaa.2016.04.003>; the locator above refers to the arXiv version.
