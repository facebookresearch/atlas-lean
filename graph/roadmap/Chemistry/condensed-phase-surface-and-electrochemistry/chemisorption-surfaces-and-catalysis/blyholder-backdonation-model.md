# Blyholder Donor–Acceptor Backdonation Model for CO Chemisorption

In second-order frontier-orbital perturbation theory, CO 5σ donation and metal-to-2π* backdonation each lower the energy by $-2|V|^2/\Delta\varepsilon$, and backdonation puts a positive second-order population in the antibonding 2π* orbital, lowering the C–O bond order and stretching frequency.

Let $H(\lambda)=H_0+\lambda W$ on $\mathbb{C}^M$, where $H_0=\mathrm{diag}(\varepsilon_1,\dots,\varepsilon_M)$ with distinct real $\varepsilon_i$ and $W$ is Hermitian with zero diagonal. Split the indices into an occupied set $O$ and an empty set $U$ with $\max_{i\in O}\varepsilon_i<\min_{j\in U}\varepsilon_j$, each occupied orbital holding two electrons. For small real $\lambda$ let $E(\lambda)$ be twice the sum of the $|O|$ lowest eigenvalues of $H(\lambda)$ (closed-shell energy), and let $n_j(\lambda)=2\|\Pi_O(\lambda)e_j\|^2$ be the population of the unperturbed orbital $e_j$, where $\Pi_O(\lambda)$ is the spectral projector onto the $|O|$ lowest eigenvectors. Then, as $\lambda\to0$,

$$
E(\lambda)=2\sum_{i\in O}\varepsilon_i-2\lambda^2\sum_{i\in O}\sum_{j\in U}\frac{|W_{ij}|^2}{\varepsilon_j-\varepsilon_i}+O(\lambda^3),
$$

$$
n_j(\lambda)=2\lambda^2\sum_{i\in O}\frac{|W_{ij}|^2}{(\varepsilon_j-\varepsilon_i)^2}+O(\lambda^3)\qquad(j\in U),
$$

and occupied–occupied couplings contribute nothing at second order.

**Application to CO.** Let $O$ contain the CO $5\sigma$ orbital and the filled metal d orbitals $d_f$, and $U$ contain the CO $2\pi^*$ orbital and the empty metal d orbitals $d_e$. The energy contains the $\sigma$-donation terms $-2\lambda^2|W_{5\sigma,d_e}|^2/(\varepsilon_{d_e}-\varepsilon_{5\sigma})$ and the $\pi$-backdonation terms $-2\lambda^2|W_{d_f,2\pi^*}|^2/(\varepsilon_{2\pi^*}-\varepsilon_{d_f})$, each negative. The $2\pi^*$ population $n_{2\pi^*}$ is positive at order $\lambda^2$ whenever some $W_{d_f,2\pi^*}\neq0$. If the C–O bond order is $B=B_0-n_{2\pi^*}/2$ (treating $5\sigma$ as nonbonding for C–O) and the C–O force constant $\kappa(B)$ is strictly increasing in $B$, then the harmonic frequency $\omega=\sqrt{\kappa(B)/m_r}$, with $m_r$ the C–O reduced mass, is strictly decreasing in $n_{2\pi^*}$: backdonation red-shifts the C–O stretch.

## Context

Blyholder's picture of synergic σ donation and π backdonation is the standard explanation of CO bonding on transition metals and of the red shift of the adsorbed C–O stretch. The same donor–acceptor bookkeeping is used for many adsorbates with filled donor and empty acceptor frontier orbitals.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because the levels are distinct, analytic perturbation theory gives eigenvalues $E_i(\lambda)=\varepsilon_i+\lambda^2\sum_{k\neq i}|W_{ik}|^2/(\varepsilon_i-\varepsilon_k)+O(\lambda^3)$ (the first-order term vanishes as $W_{ii}=0$), and the gap between $O$ and $U$ keeps the $|O|$ lowest eigenvalues continuations of the occupied levels. Summing over $i\in O$, the terms with $k\in O$ cancel pairwise by antisymmetry of $1/(\varepsilon_i-\varepsilon_k)$, leaving the stated energy. The first-order eigenvector correction has component $\lambda W_{ji}/(\varepsilon_i-\varepsilon_j)$ on $e_j$, so $\|\Pi_O(\lambda)e_j\|^2$ starts at order $\lambda^2$ with the stated coefficient. The prerequisites are Rayleigh–Schrödinger (Kato) perturbation theory for isolated eigenvalues of Hermitian matrices, analyticity of spectral projectors across a gap, and the bond-order and force-constant model hypotheses, which are modeling inputs rather than consequences.

## Sources

- [G. Blyholder, Molecular orbital view of chemisorbed carbon monoxide, J. Phys. Chem. 68 (1964) 2772–2777](https://doi.org/10.1021/j100792a006)
