# Probability that no site triggers MEC failure

In a model where each observed allele of a haplotype-assembly fragment matrix is flipped independently with a fixed probability, this page computes the probability that every SNP site keeps its bi-substitution rate at or below one half, so that no site meets the MEC failure condition.

**Fragment matrix.** Consider a diploid with $l$ heterozygous bi-allelic SNP sites and $N$ aligned reads, each covering at least two sites. The fragment matrix $R \in \{-1, 0, 1\}^{N \times l}$ has $R_{ik} = 1$ (reference allele), $-1$ (alternative allele) or $0$ (site $k$ not covered by read $i$). With $\Omega$ the set of observed entries and $M \in \{\pm 1\}^{N\times l}$ the error-free completed matrix (row $i$ equals $s_ih$, where $h = h_{ex} \in \{\pm 1\}^l$ is the true haplotype vector and $s_i \in \{\pm 1\}$ records the haplotype copy read $i$ comes from),

$$R = P_\Omega(M) + E, \qquad [P_\Omega(M)]_{ij} = \begin{cases} M_{ij}, & (i,j) \in \Omega,\\ 0, & \text{otherwise,}\end{cases}$$

where each nonzero entry of $E$ is $\pm 2$ and flips one observed allele. Such an allele swap is a **bi-substitution**; substitutions to a base that is neither allele are discarded during construction. Let $c(k) = |\{i : (i,k) \in \Omega\}|$ be the coverage of site $k$ and $E(k)$ the number of nonzero entries in column $k$ of $E$; the ratio $E(k)/c(k)$ is the **bi-substitution rate** of site $k$. A site with bi-substitution rate above $1/2$ is the failure condition of [MEC failure at bi-substitution rate above 1/2](mec-failure-at-bi-substitution-rate-above-1-2.md).

**Theorem.** Suppose bi-substitution errors occur independently at each observed entry with probability $p_e$, so $E(j) \sim \mathrm{Binomial}(c(j), p_e)$ independently across sites. Then the probability that no site has bi-substitution rate above $1/2$ is

$$P\{\text{c-MEC}\} = \prod_{j=1}^{l} \ \sum_{n=0}^{\lfloor c(j)/2 \rfloor} \binom{c(j)}{n} p_e^{\,n} (1-p_e)^{c(j)-n}.$$

## Expansion

The theorem multiplies, over independent sites, the binomial probability that site $j$ has at most $\lfloor c(j)/2 \rfloor$ errors.

Because the product runs over all $l$ sites, $P\{\text{c-MEC}\}$ decays geometrically with haplotype length at fixed coverage, and low-coverage sites dominate the failure probability. Plugging in typical error profiles, high-accuracy short reads keep $P\{\text{c-MEC}\}$ near $1$ already at moderate coverage, whereas error-prone long reads need substantially higher coverage; simulations with a max-cut based MEC assembler show switch error decreasing with coverage accordingly.

## Sources

- S. Majidian, M. H. Kahaei, D. de Ridder, "Minimum error correction-based haplotype assembly: Considerations for long read data", PLOS ONE 15 (2020) e0234470, Theorem 2 (Eqs. (7)–(9)), section Analysis of MEC performance, <https://doi.org/10.1371/journal.pone.0234470>, PMCID PMC7292361.
