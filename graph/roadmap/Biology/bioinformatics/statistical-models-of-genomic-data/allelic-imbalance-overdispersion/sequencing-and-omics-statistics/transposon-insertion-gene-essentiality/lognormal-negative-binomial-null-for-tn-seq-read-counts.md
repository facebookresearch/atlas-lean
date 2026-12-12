# Lognormal–negative binomial null for Tn-Seq read counts (FiTnEss)

In a transposon insertion sequencing experiment with a mariner-type transposon, let gene $g$ contain $N_g$ usable TA insertion sites and let $n_g$ be the total number of reads mapped to those sites. The FiTnEss null model for **nonessential** genes is hierarchical: the gene has a fitness parameter $p_g > 0$ with

$$\frac{1}{p_g} \sim \mathrm{LogNormal}(\mu, \sigma^2),$$

and, given $p_g \le 1$, the read counts at its TA sites are independent geometric variables on $\{0, 1, 2, \dots\}$ with success probability $p_g$, independent of $N_g$; the source's Results and Materials and Methods do not say how draws with $p_g > 1$ are treated (see the Expansion). Hence, given $p_g \le 1$, the gene total is negative binomial,

$$n_g \mid p_g \sim \mathrm{NegBin}(N_g, p_g), \qquad \mathbb P(n_g = n \mid p_g) = \binom{n + N_g - 1}{n} p_g^{N_g}(1-p_g)^n,$$

and marginally $n_g$ follows what the source's Materials and Methods call "a lognormal − negative binomial distribution". The two parameters $(\mu, \sigma)$ are fitted conservatively per dataset, using genes with a median number of TA sites and the top 75% of reads per gene (nonessential genes). A gene is tested by the lower-tail p-value

$$\pi_g = \mathbb P\big(n^*_{N_g} \le n_g\big),$$

where $n^*_{N_g}$ has the null distribution for genes with $N_g$ sites; p-values are adjusted across genes by the Holm–Bonferroni (family-wise error) or Benjamini–Hochberg (false discovery rate) procedure, and a gene is called essential when its adjusted p-value is below $0.05$ in both replicates.

## Remarks

**The source's version.** Poulsen et al.'s Materials and Methods say: "For each Tn-Seq dataset, a lognormal − negative binomial distribution was conservatively fit using genes with a median number of TA sites and the top 75% of reads per gene (nonessential genes) to identify parameters $(\mu,\sigma)$." ("Determining Essential Genes from Tn-Seq Data Using FiTnEss"). Their Results describe the selection differently: "we are conservative in including nonessential genes: We take only genes from the extreme right side of the distribution (top 75% of genes with the most reads, with 10 TA sites)." ("FiTnEss: A Statistical Model to Identify Essential Genes"). The statement follows the Materials and Methods.

Poulsen et al. write that "The distribution of nonessential genes can be well fit by a model in which the read counts at TA sites in a gene follow a geometric distribution with probability pg, with 1/pg drawn from a log-normal distribution" (Results, "FiTnEss: A Statistical Model to Identify Essential Genes"); this fails for $\sigma \ne 0$, see the Expansion.

## Expansion

A sum of $N$ independent geometric variables with common success probability $p$ is negative binomial with size $N$, so the only gene-specific input besides the counts is the number of insertion sites, which governs detection power: genes with few TA sites cannot be called essential with confidence however few reads they have. Random effects on $1/p_g$ capture gene-to-gene fitness variation among nonessential genes; the lognormal shape reproduces the bimodal reads-per-gene distribution, with essential genes forming the low mode. Poulsen et al. verified the assumption that per-site read counts do not depend on gene length by comparing randomly sampled TA sites across genes of different sizes, computed the null distribution for each $N_g$ category by numerical sampling, and validated calls against clean gene deletions. Applied to nine *Pseudomonas aeruginosa* strains on five media, the model defined 321 core essential genes.

Derived here, not stated in the source: for $\sigma \ne 0$ the source's model cannot hold as written. A log-normal variable is below $1$ with probability $\mathbb P(1/p_g < 1) = \Phi(-\mu/|\sigma|) > 0$, where $\Phi$ is the standard normal distribution function, for instance about $0.00135$ at $\mu = 3$, $\sigma = 1$; on that event $p_g > 1$, and no geometric law has success probability $p_g$. The source's Results and Materials and Methods do not say how such draws are treated. Two readings make the model well defined: capping the success probability at $1$, that is, using $1/\max(1/p_g, 1)$, under which a draw with $1/p_g \le 1$ gives no reads at any site of the gene; or conditioning the log-normal law on $1/p_g > 1$. The cap leaves every draw with $1/p_g \ge 1$ unchanged, while conditioning rescales the law of those draws by $1/\big(1 - \Phi(-\mu/|\sigma|)\big)$. Neither section chooses one.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy, et al., "Defining the core essential genome of *Pseudomonas aeruginosa*", Proceedings of the National Academy of Sciences USA 116 (2019), <https://doi.org/10.1073/pnas.1900570116> (PMC6525520), Results "FiTnEss: A Statistical Model to Identify Essential Genes" and Materials and Methods.
