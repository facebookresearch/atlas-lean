# Minimum error correction as structured low-rank factorization

Consider $m$ variant sites, $k \ge 1$ haplotypes and $n$ reads. Encode each allele as a standard basis vector in $\{0,1\}^4$ (so biallelic and polyallelic sites are handled uniformly). The reads form a binary tensor $\mathcal R \in \{0,1\}^{n \times m \times 4}$, whose fibre $\mathcal R_{ij:}$ is the allele of read $i$ at site $j$ (zero if uncovered), and the haplotypes a tensor $\mathcal V \in \{0,1\}^{m \times k \times 4}$, whose fibre $\mathcal V_{jp:}$ is the allele of haplotype $p$ at site $j$. Let $\Omega_i$ be the fibres $(i,j)$ at the sites $j$ covered by read $i$, $\Omega = \bigcup_i \Omega_i$, and $P_\Omega$ the projection keeping the entries of the fibres in $\Omega$ and zeroing the others. For fibres $a_1, a_2$, each an encoded allele or $0$, let $d(a_1, a_2) = 1$ if $a_1, a_2 \neq 0$ and $a_1 \neq a_2$, and $d(a_1, a_2) = 0$ otherwise. Let $\bar R \in \{0,1\}^{n \times 4m}$ and $\bar V \in \{0,1\}^{4m \times k}$ be the mode-1 unfoldings, with the columns of $\bar R$ and the rows of $\bar V$ indexed by the same pairs $(j, l) \in [m] \times [4]$: $\bar R_{i,(j,l)} = \mathcal R_{ijl}$ and $\bar V_{(j,l),p} = \mathcal V_{jpl}$.

**MEC.** The minimum error correction score of the haplotypes is

$$\mathrm{MEC} = \sum_{i=1}^n \min_{p \in [k]} \sum_{j=1}^m d(\mathcal R_{ij:}, \mathcal V_{jp:}).$$

**Factorization identity.** Since a mismatching one-hot pair has squared distance $2$,

$$\mathrm{MEC} = \min_{U}\ \tfrac12 \big\|P_\Omega\big(\bar R - U\bar V^{\top}\big)\big\|_F^2,$$

where each row of $U \in \{0,1\}^{n \times k}$ is a standard basis vector assigning the read to one haplotype. Minimizing over the haplotypes as well, the least MEC score over all haplotype tensors $\mathcal V$ is $\min_{U, \bar V} \tfrac12 \|P_\Omega(\bar R - U\bar V^{\top})\|_F^2$, with $\bar V$ ranging over their unfoldings.

**Descent.** For real matrices $U \in \mathbb R^{n \times k}$ and $\bar V \in \mathbb R^{4m \times k}$ let $f(U, \bar V) = \tfrac12 \|P_\Omega(\bar R - U\bar V^{\top})\|_F^2$; it is convex in each factor when the other is fixed. Let $C \in (0, 2)$, and start from any $\bar V$ and any $U$ whose rows are standard basis vectors (the constraint on the rows of $U$ in Eq. (8)). Alternate the exhaustive update of each row of $U$ over the standard basis vectors (Eq. (9)) with the projected gradient step $\bar V \leftarrow \Pi_{[0,1]}(\bar V - \alpha\nabla f(\bar V))$ at the updated $U$ (Eq. (10)), where $\nabla f(\bar V) = -P_\Omega(\bar R - U\bar V^{\top})^{\top} U$, $\alpha = C\|\nabla f(\bar V)\|_F^2 / \|P_\Omega(U\nabla f(\bar V)^\top)\|_F^2$ is the step size of Eq. (11), and $\Pi_{[0,1]}$ projects each entry onto $[0,1]$. Then the value of $f$ does not increase: if a round takes $(U, \bar V)$ to $(U', \bar V')$, then $f(U', \bar V') \le f(U, \bar V)$.

## Remarks

The correct phasing rate of reconstructed haplotypes $\mathcal V$ against the true haplotypes $\mathcal V^t$ is

$$\mathrm{CPR} = 1 - \frac{1}{mk}\min_{\mathcal M}\sum_{i,j} d\big(\mathcal M(\mathcal V)_{ij:}, \mathcal V^{t}_{ij:}\big),$$

with $\mathcal M$ ranging over matchings of reconstructed to true haplotypes.

Relaxing $\bar V_{ij} \in \{0,1\}$ to $[0,1]$ gives a relaxation of the joint minimum. AltHap searches for a solution of the relaxation by alternating the exhaustive row-wise update of $U$ with the projected gradient steps above. The source says that the objective decreases as one alternates; the inequality its Additional file 1 proves for the iterates, $f(U_{t+1}, \bar V_{t+1}) \le f(U_t, \bar V_t)$, is not strict.

**Recovery guarantee.** Let $\bar M = U\bar V^\top$ be $\mu$-incoherent with condition number $\kappa$, let each fibre be observed uniformly with probability $p$, and let $C_{\mathrm{snp}} = mp$, $C_{\mathrm{seq}} = np$ and $p_e$ be the read error rate. There are numerical constants $C_0, C_1 > 0$ such that if $\Omega$ is uniformly generated at random and

$$C_{\mathrm{snp}} > \max\Big\{C_0\,\big(\mu^4 k^{14}\kappa^{12} C_{\mathrm{seq}}\big)^{1/3},\ \frac{p_e k^2 \kappa^6}{2C_1}\Big\},$$

then with probability at least $1 - m^{-3}$ the alternating solution satisfies $\|\bar M - U^*\bar V^{*\top}\|_F^2 \le C_1\kappa^4 p_e k m / (2C_{\mathrm{snp}})$, and $\mathbb E\{\mathrm{MEC}\} \le 2p_e\big(C_{\mathrm{seq}} m + \kappa^4 C_1 k\big)$.

## Expansion

Writing each read's best haplotype as the argmin of a squared Frobenius distance and stacking the indicator rows into $U$ converts the minimum over assignments into a minimum over a binary factor, so MEC is exactly a masked rank-$k$ factorization with combinatorial constraints. The alternating scheme decreases $f$ because each subproblem is convex and the box $[0,1]$ is convex. The guarantee follows from matrix-completion perturbation analysis showing local convexity around the global optimum, combined with a spectral initialization; the error term grows with the sequencing error rate and the number of haplotypes, so polyploid assembly is harder than diploid at equal coverage.

## Sources

- A. Hashemi, B. Zhu, H. Vikalo, "Sparse tensor decomposition for haplotype assembly of diploids and polyploids", BMC Genomics 19 (Suppl 4) (2018) 191, Methods, Eqs. 1–16, Definition 1 and Theorems 1–2, and Additional file 1 ("Derivation of the proposed step size"), <https://doi.org/10.1186/s12864-018-4551-y>, PMCID PMC5872563.
