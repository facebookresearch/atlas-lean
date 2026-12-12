# Coulson–Longuet-Higgins alternant polarizability sign theorem

In a closed-shell alternant hydrocarbon, raising the Coulomb integral of atom $s$ lowers the $\pi$-charge on atoms of the same parity and raises it on atoms of the opposite parity: $\varepsilon_r\varepsilon_s\,\partial q_r/\partial\alpha_s\le0$, strictly for $r=s$.

Let $G$ be a finite simple bipartite graph with parts $V_+$, $V_-$, $n\ge2$ vertices and nonsingular adjacency matrix $A$ (no nonbonding orbitals, hence $n$ even). Put $\varepsilon_r=1$ on $V_+$ and $\varepsilon_r=-1$ on $V_-$. For real Coulomb integrals $\alpha_1,\dots,\alpha_n$ and a fixed $\beta<0$ consider $H(\alpha)=\operatorname{diag}(\alpha_1,\dots,\alpha_n)+\beta A$, place $n$ electrons in the $n/2$ lowest orbitals, and let $q_r(\alpha)=2\sum_{j\le n/2}c_{jr}^2$ be the charge on atom $r$, where $c_j$ are orthonormal eigenvectors of the $n/2$ lowest eigenvalues. Near any point with all $\alpha_s$ equal to a common $\alpha$, the occupied and empty levels are separated by a gap, $q_r$ is a smooth function of $\alpha$, and the atom–atom polarizabilities $\pi_{rs}=\partial q_r/\partial\alpha_s$ at that point satisfy

$$\pi_{rs}=\frac{4\varepsilon_r\varepsilon_s}{\beta}\int_0^\infty\Big(\big(e^{-tA}P_+\big)_{rs}\Big)^2dt,$$

where $P_+$ is the spectral projection of $A$ onto its positive eigenvalues. Hence $\pi_{rs}=\pi_{sr}$, $\pi_{rs}\le0$ if $r,s$ have the same parity, $\pi_{rs}\ge0$ if they have opposite parity, and $\pi_{rr}<0$. Moreover $\pi_{rs}=0$ iff $(Q_\mu)_{rs}=0$ for every positive eigenvalue $\mu$ of $A$, with $Q_\mu$ the projection onto its eigenspace. (Measured in units of $\beta^{-1}$, i.e. for $\beta\,\pi_{rs}$, all signs reverse.)

## Context

Graduate quantum chemistry. The alternation of polarizability signs underlies the alternating-polarity rule for substituent effects in alternant hydrocarbons: a heteroatom perturbation at one atom shifts charge onto atoms of opposite parity. The nonsingularity hypothesis excludes degenerate nonbonding levels at the Fermi energy, where $q_r$ is not differentiable.

## Depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)
- [Coulson–Rushbrooke pairing theorem for alternant hydrocarbons](coulson-rushbrooke-pairing-theorem.md)

## Proof depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)
- [Coulson–Rushbrooke pairing theorem for alternant hydrocarbons](coulson-rushbrooke-pairing-theorem.md)

## Expansion

First-order perturbation of the occupied spectral projection gives $\pi_{rs}=4\sum_{j\,\mathrm{occ}}\sum_{k\,\mathrm{empty}}c_{jr}c_{js}c_{kr}c_{ks}/(E_j-E_k)$ with $E=\alpha+\lambda\beta$; the occupied orbitals are those with $\lambda>0$ and $E_j-E_k=\beta(\lambda_j-\lambda_k)$. By Coulson–Rushbrooke pairing the empty orbitals are $Dc_{j'}$ with eigenvalue $-\lambda_{j'}$, so $\pi_{rs}=\frac{4\varepsilon_r\varepsilon_s}{\beta}\sum_{j,j'\,\mathrm{occ}}\frac{x_jx_{j'}}{\lambda_j+\lambda_{j'}}$ with $x_j=c_{jr}c_{js}$, and $\frac1{\lambda_j+\lambda_{j'}}=\int_0^\infty e^{-t(\lambda_j+\lambda_{j'})}dt$ turns the double sum into $\int_0^\infty(\sum_jx_je^{-t\lambda_j})^2dt=\int_0^\infty((e^{-tA}P_+)_{rs})^2dt\ge0$. It vanishes iff the exponential sum vanishes identically, i.e. iff $(Q_\mu)_{rs}=0$ for each positive $\mu$; for $r=s$ the diagonal entries $(Q_\mu)_{rr}$ sum to $\tfrac12$ by uniform charge, so some is positive. Lean ingredients: analytic dependence of spectral projections on a gapped Hermitian family and its first-order formula, the pairing theorem, and the Laplace-transform identity.

## Sources

- Charles Alfred Coulson and Hugh Christopher Longuet-Higgins, *The electronic structure of conjugated systems I. General theory*, Proceedings of the Royal Society of London. Series A. Mathematical and Physical Sciences 191(1024) (1947) 39–60. <https://doi.org/10.1098/rspa.1947.0102>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
