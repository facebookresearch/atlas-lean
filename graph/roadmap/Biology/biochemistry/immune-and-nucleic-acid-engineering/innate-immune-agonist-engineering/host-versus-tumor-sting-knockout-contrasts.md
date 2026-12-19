# Host-versus-tumor STING knockout contrasts in melanoma

**Definition.** Dosta et al. crossed wild-type and STING-knockout C57BL/6 hosts with wild-type and STING-knockout B16-F10 melanoma cells and reported mean tumor-growth curves for cohorts treated with cyclic-dinucleotide-conjugated nanoparticles (preprint v1, p. 27, Fig. 6a–b caption). Write $h,c\in\{0,1\}$ for the host and tumor-cell STING genotypes, respectively, with $0$ denoting knockout and $1$ denoting wild type. Let $T\subseteq[0,\infty)$ be the set of times measured from treatment initiation at which mean tumor volume is reported for all four treated cohorts. For $t\in T$, let $V_{h,c}(t)\in[0,\infty)$ be the mean tumor volume, in cubic millimeters, of the treated cohort with genotypes $(h,c)$.

For $t\in T$, define the knockout contrast map $D_t:\{0,1\}^2\to\mathbb{R}^2$ by

$$
D_t(h,c)=\bigl(V_{0,c}(t)-V_{1,c}(t),\;V_{h,0}(t)-V_{h,1}(t)\bigr).
$$

The first coordinate compares host genotypes at fixed tumor-cell genotype; the second compares tumor-cell genotypes at fixed host genotype. In particular, $D_t(1,1)$ compares each single knockout with the cohort that is wild type in both compartments. These are contrasts between treated cohorts, not treatment effects relative to genotype-matched untreated cohorts.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Dosta et al., “Conjugated STING-agonist nanoparticles enhance antitumor immunity in multiple tumor models,” Research Square preprint, version 1 (2022), p. 27, Fig. 6a–b caption. https://doi.org/10.21203/rs.3.rs-1647238/v1
