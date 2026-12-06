# Identifiability of the hierarchical cell-type mixture model for methylation

**Multiplicative confounding.** Let $O_{ji}$ be the methylation level at CpG site $j$ in sample $i$, a mixture of $K$ cell types with proportions $p_{ki} \ge 0$, $\sum_k p_{ki} = 1$. If site $j$ shifts by $\delta_{j1}$ in cell type 1 in cases ($Z_i = 1$) only, then

$$O_{ji} = \delta_{j1}\, p_{1i}\, Z_i + \sum_{k=1}^K \mu_{jk}\, p_{ki} + \epsilon_{ji},$$

so the cell proportion multiplies the phenotype effect; the coefficient $\tau_j$ of $Z_i$ in the additive model $O_{ji} = \alpha_j + \tau_j Z_i + \sum_{k<K} b_{jk}\hat p_{ki} + \epsilon_{ji}$ generally differs from $\delta_{j1}$.

**Hierarchical model.** For $n$ samples, $m$ sites and $q$ phenotypes with covariates $x_{i\ell}$, the cell-type-specific methylation of sample $i$ at site $j$ in cell type $k$ is $\mathcal{N}\big(\mu_{jk} + \sum_\ell x_{i\ell}\beta_{jk\ell},\ \sigma^2_{jk}\big)$, and the observed level is the $P_i$-weighted mixture plus noise of variance $\sigma^2_{\epsilon j}$. Integrating out the cell-type-specific levels gives the likelihood

$$L(\Theta \mid O) = \prod_{i=1}^n\prod_{j=1}^m \mathcal{N}\Big(O_{ji};\ P_i^{\mathsf T}\mu_j + \sum_{\ell=1}^q x_{i\ell}\, P_i^{\mathsf T} B_\ell(j),\ \sum_{k=1}^K \sigma^2_{jk} P_{ik}^2 + \sigma^2_{\epsilon j}\Big),$$

with parameters $\Theta = \{P_i, \mu_j, B_\ell(j), \sigma^2_{jk}, \sigma^2_{\epsilon j}\}$, where $P_i$ is the composition vector of sample $i$, $\mu_j$ the baseline methylation vector and $B_\ell(j) = (\beta_{j1\ell},\dots,\beta_{jK\ell})$ the cell-type-specific effects of phenotype $\ell$. Write $P = (P_1,\dots,P_n)$ ($K \times n$), $J_1 = \mathbf{1}_n\mathbf{1}_K^{\mathsf T}$, $J_{x_\ell} = x_\ell \mathbf{1}_K^{\mathsf T}$ and $\odot$ for the entrywise product.

**Theorem (identifiability).** Let $\Theta$ and $\tilde\Theta$ be two parameter sets whose composition vectors $P_i$ and $\tilde P_i$ have nonnegative entries summing to $1$, and whose observed variances $\sum_{k=1}^K \sigma^2_{jk}P_{ik}^2 + \sigma^2_{\epsilon j}$ and $\sum_{k=1}^K \tilde\sigma^2_{jk}\tilde P_{ik}^2 + \tilde\sigma^2_{\epsilon j}$ are positive for every $i$ and $j$. Suppose (a) for each cell type $k$ there exists a CpG site $r_k$ such that $B_\ell(r_k) = 0$ for any phenotype $\ell$ and $\mu_{r_k k} = 1$ while $\mu_{r_k k'} = 0$ for $k' \ne k$, and such that, at the same site $r_k$, $\tilde B_\ell(r_k) = 0$ for any phenotype $\ell$ and $\tilde\mu_{r_k k} = 1$ while $\tilde\mu_{r_k k'} = 0$ for $k' \ne k$; and (b) the cellular compositions $P$ of $\Theta$ satisfy

$$\operatorname{rank}\big(J_1 \odot P^{\mathsf T},\ J_{x_1}\odot P^{\mathsf T},\ \dots,\ J_{x_q}\odot P^{\mathsf T}\big) = (q+1)K \quad\text{and}\quad \operatorname{rank}\big((\mathbf{1}_n, P^{\mathsf T}) \odot (\mathbf{1}_n, P^{\mathsf T})\big) = K + 1.$$

Then $L(\Theta \mid O) = L(\tilde\Theta \mid O)$ for any $O$ implies $\Theta = \tilde\Theta$.

## Remarks

**The source's version.** Luo, Yang and Wei state their Theorem 1 as: "If (a) for each cell type $k$, there exists a CpG site $r_k$ such that $B_\ell(r_k)=0$ for any phenotype $\ell$ and $\mu_{r_kk}=1$ while $\mu_{r_kk'}=0$ for $k'\ne k$, and (b) the cellular compositions $\mathbf{P}$ satisfies that $\operatorname{rank}((\mathbf{J}_1\odot\mathbf{P}^T,\mathbf{J}_{x_1}\odot\mathbf{P}^T,\dots,\mathbf{J}_{x_\ell}\odot\mathbf{P}^T,\dots,\mathbf{J}_{x_q}\odot\mathbf{P}^T))=(q+1)K$ and $\operatorname{rank}((\mathbf{1}_n,\mathbf{P}^T)\odot(\mathbf{1}_n,\mathbf{P}^T))=K+1$, then the HIRE model is identifiable. In other words, $L(\Theta\mid\mathbf{O})=L(\tilde\Theta\mid\mathbf{O})$ for any $\mathbf{O}$ implies $\Theta=\tilde\Theta$" (Methods, "Identifiability of HIRE"). As printed, with (a) on $\Theta$ alone, or on each parameter set at its own sites, this fails; see the Expansion.

Its proof uses the anchor sites of $\tilde\Theta$ at the same sites as those of $\Theta$: "Taking $j = r_k$ in Eq. (8), we have $LHS=\mathbf{P}_i^T\boldsymbol{\mu}_{r_k}+\sum_{\ell=1}^q x_{i\ell}\mathbf{P}_i^T\mathbf{B}_\ell(r_k)=\mathbf{P}_i^T\boldsymbol{\mu}_{r_k}=0+P_{ki}\cdot 1+0=P_{ki}$ and similarly $RHS=\tilde P_{ki}$, so $P_{ki}=\tilde P_{ki}$, which holds for any $i$ and $k$. Hence, we obtain $\mathbf{P}=\tilde{\mathbf{P}}$" (Methods, proof of Theorem 1).

The source does not state that $\tilde\Theta$ satisfies (a) at the same sites $r_k$; its proof's "similarly $RHS=\tilde P_{ki}$" presupposes it, and the statement above states it.

Their compositions are proportions: "$p_{ki}$ is the proportion of cell type $k$ in sample $i$ with a natural constraint $\sum_{k=1}^K p_{ki}=1$" (Methods, "Multiplicative effects of cellular composition on methylation"), and they "force the cellular compositions $p_{ki}$s to be non-negative and to add up to one" (Discussion). Their Theorem 1 does not repeat this for $\Theta$ and $\tilde\Theta$; the statement above states it for both.

Their likelihood is a product of normal densities, "where $N(O:\eta,\tau^2)$ indicates the normal density with mean $\eta$ and variance $\tau^2$ at value $O$" (Methods, "Identifiability of HIRE"), and their proof uses that "the univariate normal distribution is identifiable"; both presuppose positive observed variances, which the statement above states for both parameter sets.

## Depends on

Its statement uses only the notions recalled above.

## Proof depends on

Its proof consists of the steps listed under Expansion.

## Expansion

Equality of the likelihoods for all data forces equality of every marginal normal law of $O_{ji}$, hence of its mean and variance for every $(i,j)$. At an anchor site $r_k$ the mean is exactly $p_{ki}$, so condition (a) pins down every composition vector $P_i$; this removes the rotation ambiguity that makes plain non-negative matrix factorization $O = \mu P$ non-identifiable (with constant compositions, $u_1 p_1 + u_2 p_2$ can be rewritten as $(u_1 + p_2 C)p_1 + (u_2 - p_1 C)p_2$). With $P$ known, the means at each site are linear in $(\mu_j, B_1(j),\dots,B_q(j))$ through the design matrix in the first rank condition, and the variances are linear in $(\sigma^2_{\epsilon j}, \sigma^2_{j1},\dots,\sigma^2_{jK})$ through the squared-composition matrix in the second, so full column rank makes both solutions unique. The second condition formalizes the requirement that cellular compositions vary enough across samples.

Derived here, not stated in the source: with (a) on $\Theta$ alone, or with $\tilde\Theta$ satisfying (a) at its own sites, the conclusion fails. Swapping two cell types in $P$, the $\mu_j$, the $B_\ell(j)$ and the $\sigma^2_{jk}$ leaves every mean $P_i^{\mathsf T}\mu_j + \sum_\ell x_{i\ell}P_i^{\mathsf T}B_\ell(j)$ and every variance $\sum_k \sigma^2_{jk}P_{ik}^2 + \sigma^2_{\epsilon j}$ unchanged, hence the likelihood; it keeps (a), with the two anchor sites exchanged, and (b), whose matrices only have their columns permuted. For example, take $K = 2$, $q = 1$, $m = 3$ and $n = 5$, compositions $P_i = (p_i, 1 - p_i)$ with $(p_1,\dots,p_5) = (\frac1{10}, \frac3{10}, \frac35, \frac45, \frac12)$, covariate $x_1 = (0, 1, 0, 1, 1)$, anchor sites $r_1 = 1$ and $r_2 = 2$ with $\mu_1 = (1, 0)$, $\mu_2 = (0, 1)$ and $B_1(1) = B_1(2) = 0$, a third site with $\mu_3 = (\frac3{10}, \frac7{10})$ and $B_1(3) = (\frac15, 0)$, variances $(\sigma^2_{11}, \sigma^2_{12}) = (\frac1{100}, \frac1{50})$, $(\sigma^2_{21}, \sigma^2_{22}) = (\frac3{100}, \frac1{100})$ and $(\sigma^2_{31}, \sigma^2_{32}) = (\frac1{50}, \frac1{25})$, and $\sigma^2_{\epsilon j} = \frac1{1000}$ at every site. Both rank conditions hold, with ranks $4 = (q+1)K$ and $3 = K + 1$, and the swapped parameter set $\tilde\Theta$ has the same means and variances, hence the same likelihood, with $\tilde P_1 = (\frac9{10}, \frac1{10}) \ne P_1$; in $\tilde\Theta$ the site $r_2$ is the anchor of the first cell type and $r_1$ that of the second. So the printed form gives identifiability only up to a permutation of the cell types; the shared anchor sites in (a) fix their labels.

## Sources

- X. Luo, C. Yang, Y. Wei, "Detection of cell-type-specific risk-CpG sites in epigenome-wide association studies", Nature Communications 10 (2019) 3113, Methods ("Multiplicative effects of cellular composition on methylation", Eqs. (3)–(4); "The HIRE model"; "Identifiability of HIRE": the model likelihood, Theorem 1 and its proof, Eqs. (8)–(10)), <https://doi.org/10.1038/s41467-019-10864-z>, PMCID PMC6629651.
