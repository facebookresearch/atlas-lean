# Blochl Projector-Augmented-Wave Transformation

The projector-augmented-wave operator $T=1+\sum_i(|\phi_i\rangle-|\tilde\phi_i\rangle)\langle\tilde p_i|$ maps smooth pseudo-wavefunctions to all-electron ones, and expectation values of local operators split exactly into a smooth part plus one-center corrections.

Let $\Omega_a\subset\mathbb{R}^3$ be finitely many pairwise disjoint open balls (augmentation spheres). For each $a$ let $I_a$ be a finite index set and, for $i\in I_a$, let $\phi_i,\tilde\phi_i\in H^2(\mathbb{R}^3)$ (all-electron and pseudo partial waves) and $\tilde p_i\in L^2(\mathbb{R}^3)$ (projectors) satisfy: $\phi_i-\tilde\phi_i$ vanishes outside $\Omega_a$; $\tilde p_i$ vanishes outside $\Omega_a$; and $\langle\tilde p_i|\tilde\phi_j\rangle=\delta_{ij}$ for $i,j\in I_a$. Define

$$
T=1+\sum_a\sum_{i\in I_a}\bigl(|\phi_i\rangle-|\tilde\phi_i\rangle\bigr)\langle\tilde p_i| .
$$

Let $\tilde\psi\in H^2(\mathbb{R}^3)$ satisfy the completeness hypothesis $\tilde\psi=\tilde\psi^1_a:=\sum_{i\in I_a}\tilde\phi_i\langle\tilde p_i|\tilde\psi\rangle$ on each $\Omega_a$, and put $\psi^1_a=\sum_{i\in I_a}\phi_i\langle\tilde p_i|\tilde\psi\rangle$. Then $\psi=T\tilde\psi$ satisfies

$$
\psi=\tilde\psi+\sum_a\bigl(\psi^1_a-\tilde\psi^1_a\bigr),
$$

with $\psi=\tilde\psi$ outside $\bigcup_a\Omega_a$ and $\psi=\psi^1_a$ on $\Omega_a$. Let $A$ be a linear differential operator of order at most two with smooth coefficients (or multiplication by a locally bounded function), so that $(Af)|_U$ depends only on $f|_U$ for open $U$. Then

$$
\langle\psi|A|\psi\rangle=\langle\tilde\psi|A|\tilde\psi\rangle+\sum_a\Bigl(\langle\psi^1_a|A|\psi^1_a\rangle_{\Omega_a}-\langle\tilde\psi^1_a|A|\tilde\psi^1_a\rangle_{\Omega_a}\Bigr),
$$

where $\langle f|A|g\rangle_{\Omega}=\int_\Omega\overline{f}\,Ag\,dx$, and each one-center term equals $\sum_{i,j\in I_a}\langle\tilde\psi|\tilde p_i\rangle\langle\phi_i|A|\phi_j\rangle_{\Omega_a}\langle\tilde p_j|\tilde\psi\rangle$ for the all-electron part and the analogous expression with $\tilde\phi$ for the pseudo part. The same identity holds with all one-center integrals taken over $\mathbb{R}^3$, since $\psi^1_a=\tilde\psi^1_a$ outside $\Omega_a$.

## Context

The PAW method combines the efficiency of smooth plane-wave pseudo-wavefunctions with the accuracy of all-electron calculations, and it is the default framework of many solid-state codes. Its exactness rests on this local, one-center decomposition.

## Depends on

None.

## Proof depends on

None.

## Expansion

Outside the spheres the projectors vanish, so $T\tilde\psi=\tilde\psi$; inside $\Omega_a$ only that atom's terms act, and the completeness hypothesis gives $T\tilde\psi=\tilde\psi+\psi^1_a-\tilde\psi^1_a=\psi^1_a$. Since $\phi_i-\tilde\phi_i\in H^2$ vanishes outside $\Omega_a$, the decomposition holds in $H^2$ and $A\psi$ is defined. Locality of $A$ lets one split $\int\overline\psi A\psi$ into the exterior region, where it equals the pseudo integrand, and the spheres, where it equals the one-center integrands; adding and subtracting $\int_{\Omega_a}\overline{\tilde\psi}A\tilde\psi$ gives the formula, and the boundary of each ball is a null set. Prerequisites include locality of differential operators on Sobolev functions, decomposition of integrals over a partition up to null sets, and the biorthogonality bookkeeping; in practice completeness holds only approximately, which is why it is a hypothesis.

## Sources

- P. E. Blochl, Projector augmented-wave method, Phys. Rev. B 50 (1994) 17953-17979. [doi:10.1103/PhysRevB.50.17953](https://doi.org/10.1103/PhysRevB.50.17953)
