# Sign-Problem Plateau in Full Configuration Interaction QMC

Signed FCIQMC walker dynamics realizes the projector $1-\tau(H-S)$ in expectation. Without annihilation, the total population grows at the rate of the sign-stripped matrix, whose lowest eigenvalue lies below $E_0$ unless the problem is sign-free, so the signal decays exponentially relative to noise.

Let $D\ge2$, let $H$ be a real symmetric $D\times D$ matrix (a Hamiltonian in a basis of Slater determinants), and let $E_0$ be its lowest eigenvalue. Define the sign-stripped matrix $\widetilde H$ by $\widetilde H_{ii}=H_{ii}$ and $\widetilde H_{ij}=-|H_{ij}|$ for $i\ne j$, with lowest eigenvalue $\widetilde E_0$. Fix a shift $S\in\mathbb{R}$ and a time step $\tau>0$ with $1-\tau(H_{ii}-S)\ge0$ for all $i$, and put $T=I-\tau(H-SI)$. Write $T=T^+-T^-$ with $T^\pm_{ij}=\max(\pm T_{ij},0)$, so that $T^++T^-=I-\tau(\widetilde H-SI)=:\widetilde T$.

An FCIQMC process without annihilation is a Markov chain of nonnegative integer vectors $(N^+(t),N^-(t))\in\mathbb{Z}_{\ge0}^D\times\mathbb{Z}_{\ge0}^D$ (positive and negative walkers on each determinant) satisfying

$$
\mathbb{E}\Bigl[\begin{pmatrix}N^+(t+1)\\ N^-(t+1)\end{pmatrix}\Bigm|\mathcal{F}_t\Bigr]=\begin{pmatrix}T^+&T^-\\ T^-&T^+\end{pmatrix}\begin{pmatrix}N^+(t)\\ N^-(t)\end{pmatrix}.
$$

**Theorem.** (a) *Projector in expectation.* The signed population $N=N^+-N^-$ satisfies $\mathbb{E}[N(t)]=T^t\,\mathbb{E}[N(0)]$, and the total population $|N|_{\mathrm{tot}}=N^++N^-$ satisfies $\mathbb{E}[|N|_{\mathrm{tot}}(t)]=\widetilde T^t\,\mathbb{E}[|N|_{\mathrm{tot}}(0)]$. These statements are unchanged if annihilation of opposite-sign walkers on the same determinant is added, except that the second becomes an upper bound entrywise.

(b) *Sign-stripped spectrum.* $\widetilde E_0\le E_0$.

(c) *Sign-free characterization.* Suppose the graph on $\{1,\dots,D\}$ with an edge $ij$ whenever $H_{ij}\ne0$ is connected. Then $\widetilde E_0=E_0$ if and only if there is a diagonal matrix $\Sigma$ with entries $\pm1$ such that $\Sigma H\Sigma=\widetilde H$, that is, if and only if there is no sign problem.

(d) *Exponential signal-to-noise decay.* Assume the connectivity hypothesis of (c), $\widetilde E_0<E_0$, $\tau$ small enough that $|1-\tau(\lambda-S)|\le1-\tau(E_0-S)$ for every eigenvalue $\lambda$ of $H$, and $\mathbb{E}[|N|_{\mathrm{tot}}(0)]\ne0$. Then there is a constant $C$, depending on the initial expectations, such that for all $t\ge0$

$$
\frac{\|\mathbb{E}[N(t)]\|}{\mathbb{E}[\mathbf{1}^{\mathsf T}|N|_{\mathrm{tot}}(t)]}\le C\Bigl(\frac{1-\tau(E_0-S)}{1-\tau(\widetilde E_0-S)}\Bigr)^t\to0 .
$$

## Context

FCIQMC samples the exact ground state in determinant space without a fixed-node constraint. This theorem gives the precise mechanism of its sign problem. In the source analysis, annihilation couples the two populations, and the observed plateau, a critical walker number above which the correct ground-state sign structure emerges, is the population-dynamics manifestation of the gap $E_0-\widetilde E_0$. The plateau height itself is established by analysis of the population dynamics and numerics, not by this theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is linearity of conditional expectation applied to the block matrix, using its symmetry under exchanging the two populations. Annihilation removes equal numbers of positive and negative walkers, so it preserves $N$ and can only decrease $N^++N^-$. For (b), for any real unit vector $v$, $\langle|v|,\widetilde H|v|\rangle\le\langle v,Hv\rangle$ termwise, and the Rayleigh-Ritz principle gives the inequality. For (c), if equality holds, $|\psi_0|$ is a ground state of $\widetilde H$, Perron-Frobenius on the connected nonnegative matrix $cI-\widetilde H$ makes it strictly positive, and termwise equality forces $\operatorname{sgn}(\psi_i)\operatorname{sgn}(\psi_j)H_{ij}=-|H_{ij}|$; the converse is a similarity transformation. For (d), the numerator is bounded by the spectral decomposition of $T$, and the denominator is bounded below by Perron-Frobenius for the irreducible nonnegative matrix $\widetilde T$, whose positive eigenvector has positive overlap with every nonzero nonnegative vector. Prerequisites: the Perron-Frobenius theorem for irreducible nonnegative matrices, the Rayleigh-Ritz principle, and spectral asymptotics of matrix powers.

## Sources

- J. S. Spencer, N. S. Blunt, W. M. C. Foulkes, The sign problem and population dynamics in the full configuration interaction quantum Monte Carlo method, J. Chem. Phys. 136 (2012) 054110. [doi:10.1063/1.3681396](https://doi.org/10.1063/1.3681396)
- G. H. Booth, A. J. W. Thom, A. Alavi, Fermion Monte Carlo without fixed nodes: A game of life, death, and annihilation in Slater determinant space, J. Chem. Phys. 131 (2009) 054106. [doi:10.1063/1.3193710](https://doi.org/10.1063/1.3193710)
