# The infinitesimal model as a limit of many loci

In the
infinitesimal model the genetic component of a trait is distributed within each family as a normal
random variable centred at the average of the parental genetic components, with a variance independent
of the parental traits. Barton, Etheridge and Véber (2017) obtain the model as the limit, as the number
$M$ of underlying loci tends to infinity, of a model with Mendelian inheritance, mutation and
environmental noise in which the genetic component is purely additive: within each family the genetic
components of the current generation are normally distributed with a variance independent of ancestral
traits, up to an error that tends to $0$ as $M \to \infty$, for which they give an explicit rate.

## Proof depends on

- [Berry–Esseen bound for the segregation deviation](abs-segregation-cdf-sub-le.md)

## Expansion

A sound expansion uses the one-generation normal approximation of the
[offspring segregation deviation](segregation-deviation.md) given the parents (the Berry–Esseen bound
above, for unlinked loci with additive effects of order $1/\sqrt M$) as the base step. It then states, as a page of its own, the bridge from that
one-generation statement to the many-generation result, with the source's conditioning on the whole
pedigree and on the trait values of ancestors, its conditions on the allelic effects, mutation and
environmental noise, and the distance in which the error is measured, and finally the multi-generation
result.

- Define the additive model with $M$ loci: the scaled allelic effect at locus $l$ in individual $j$ is $\eta^j_l$, centred on its ancestral mean and bounded by $|\eta^j_l|\le B$; the genetic component of the trait is $Z^j=\bar z_0+\sum_{l=1}^M\eta^j_l/\sqrt M$; the observed trait is $\widetilde Z^j=Z^j+E^j$ with independent $E^j\sim\mathcal N(0,\sigma_E^2)$; the founders in generation zero are unrelated, with $Z^j=\bar z_0+\sum_{l=1}^M\widehat\eta^j_l/\sqrt M$ for independent mean-zero ancestral effects $\widehat\eta^j_l$ (independent over $j$, with $\widehat\eta^j_l$ distributed as $\widehat\eta_l$) and $\widehat\sigma_M^2=\frac1M\sum_{l=1}^M\mathrm{Var}(\widehat\eta_l)\to\widehat\sigma^2$; and locus $l$ of individual $j$ is inherited from its first parent $j[1]$ when the Bernoulli$(1/2)$ variable $X^j_l$ equals $1$ and from its second parent $j[2]$ otherwise (Barton, Etheridge and Véber, 2017, Section 3.1, items 1–5 and "Inheritance", pp. 57–58, equations (7) and (8)).
- Define $N_t$ as the number of individuals in generation $t$, $\mathcal P(t)$ as the pedigree relationships between all individuals up to and including generation $t$, $\widetilde Z(t)$ as the observed traits of all individuals of the pedigree up to and including generation $t$, $R^j=Z^j-(Z^{j[1]}+Z^{j[2]})/2$ for an individual $j$ of generation $t$, $(\Sigma^M_t)_{jj}=\frac1{4M}\sum_{l=1}^M\mathbb E\bigl[(\eta^{j[1]}_l-\eta^{j[2]}_l)^2\mid\mathcal P(t)\bigr]$ (the segregation variance among the offspring of $j[1]$ and $j[2]$ given the pedigree alone), $\underline\Sigma^M_t$ as the minimum segregation variance of any family in the pedigree up to generation $t$, $\bar\Delta^M_t(z)$ as the maximum over the individuals $i$ of the pedigree up to generation $t-1$ of $|z^i-(z^{i[1]}+z^{i[2]})/2|$, and $C(\sigma^2,|z|)=\frac{C'|z|}{\sqrt{\sigma_E^2+\sigma^2}}+\frac{C''}{\sigma\,p(\sigma_E^2+\sigma^2,|z|)}\bigl(1+\frac1{\sigma^2}\bigr)$, where $p(s^2,x)$ is the density at $x$ of an $\mathcal N(0,s^2)$ random variable and the constants $C',C''$ depend only on $B$ (Barton, Etheridge and Véber, 2017, Section 3.1, "Assumptions and Notation", "Conditioning" and "Main result in the additive case", pp. 57–59, equations (9), (11) and (12)).
- Prove that in generation zero, for every $\beta\in\mathbb R^{N_0}$, the distribution function of $\sum_i\beta_i(Z^i-\bar z_0)/(\|\beta\|_2\widehat\sigma_M)$ is within $\frac{C}{\|\beta\|_2\sqrt M\widehat\sigma_M}\bigl(1+\frac1{\|\beta\|_2^2\widehat\sigma_M^2}\bigr)$ of $\Phi$, with $C$ depending only on $B$ and $\|\beta\|_1$ (Barton, Etheridge and Véber, 2017, Section 3.1.1, p. 60, equation (14), and Appendix B, p. 68, equation (21)).
- Prove that if $Y_1,\dots,Y_n$ are random variables having a dependency graph whose maximal degree is strictly less than $D$, with $|Y_l-\mathbb E[Y_l]|\le b$ almost surely for $l=1,\dots,n$, $\mathbb E[\sum_{l=1}^nY_l]=\lambda$ and $\mathrm{Var}(\sum_{l=1}^nY_l)=\sigma^2>0$, then for every real $w$, $\bigl|\mathbb P[(\sum_{l=1}^nY_l-\lambda)/\sigma\le w]-\Phi(w)\bigr|\le\frac1\sigma\bigl(\frac{Db}{\sqrt{2\pi}}+16\bigl(\frac n{\sigma^2}\bigr)^{1/2}D^{3/2}b^2+10\,\frac n{\sigma^2}\,D^2b^3\bigr)$, where a dependency graph is a graph on $\{1,\dots,n\}$ such that $\{Y_l:l\in A_1\}$ and $\{Y_l:l\in A_2\}$ are independent whenever no edge joins the disjoint sets $A_1$ and $A_2$ (used without proof in Barton, Etheridge and Véber, 2017, Appendix A, Definition A.1 and Theorem A.2, pp. 67–68, citing Rinott, 1994, *On normal approximation rates for certain sums of dependent random variables*, Theorem 2.2).
- Prove that in the first generation $\bigl|\mathbb P[\eta^{j[1]}_l=x\mid\mathcal P(1),\widetilde Z(0)=z]-\mathbb P[\eta^{j[1]}_l=x]\bigr|\le\frac1{\sqrt M}C(\widehat\sigma_M^2,\bar\Delta^M_1(z))$ (Barton, Etheridge and Véber, 2017, Section 3.1.3, p. 60, and Appendices C and D, p. 69).
- Prove that for distinct individuals $i\ne j$ of generation $t$, $\mathbb E[R^iR^j\mid\mathcal P(t),\widetilde Z(t-1)=z]=0$ (stated without proof in Barton, Etheridge and Véber, 2017, Sections 3.1.3 and 3.1.4, p. 60, and Appendices D and E, pp. 69 and 71).
- Prove that for an individual $j$ of generation $t$ and a locus $l$ there is $\alpha\in[-1,1]$ with $\mathbb P[\eta^{j[1]}_l=x\mid\mathcal P(t),\widetilde Z(t-1)=z]=\mathbb P[\eta^{j[1]}_l=x\mid\mathcal P(t)]\bigl(1+\frac\alpha{\sqrt M}C(\underline\Sigma^M_t,\bar\Delta^M_t(z))\bigr)$, the probabilities read as densities when the allelic effects are continuous (stated without proof in Barton, Etheridge and Véber, 2017, Appendix E, pp. 70–71).
- Prove that $\mathbb E[(R^j)^2\mid\mathcal P(t),\widetilde Z(t-1)=z]$ converges, as $M\to\infty$, to the limit of $(\Sigma^M_t)_{jj}$ (stated without proof in Barton, Etheridge and Véber, 2017, Section 3.1.4, p. 60, and Appendix E, p. 71).
- Define house-of-cards mutation at rate $\mu$: independently for each locus $l$ of each individual $j$, a Bernoulli$(\mu)$ variable $M^j_l$ equals $1$ when locus $l$ mutates in $j$, in which case the scaled allelic effect at $l$ in $j$ is an independent copy $\check\eta^j_l$ of a random variable $\check\eta_l$ with $|\check\eta_l|\le B$, and otherwise it is inherited from $j[1]$ or $j[2]$ as above; write $\bar z_\mu=\bar z_0+\mathbb E[\sum_{l=1}^M\check\eta_l/\sqrt M]$, $\check\sigma_M^2=\frac1M\sum_{l=1}^M\mathrm{Var}(\check\eta_l)$ and $R^j_\mu=Z^j-\mu\bar z_\mu-(1-\mu)(Z^{j[1]}+Z^{j[2]})/2$ (Barton, Etheridge and Véber, 2017, Section 3.1, "Mutation", p. 59, Table 1, p. 58, and Appendix D, p. 69, equation (22)).
- Prove that for an individual $j$ of generation $t$, $\mathbb E[(R^j_\mu)^2\mid\mathcal P(t)]=\frac{(1-\mu)^2}{4}\frac1M\sum_{l=1}^M\mathbb E\bigl[(\eta^{j[1]}_l-\eta^{j[2]}_l)^2\mid\mathcal P(t)\bigr]+\bigl(1-(1-\mu)^2\bigr)\check\sigma_M^2+2\mu(1-\mu)^t\frac1M\sum_{l=1}^M\Bigl(\frac{\mathbb E[(\widehat\eta_l-\check\eta_l)^2]}2-\mathrm{Var}(\check\eta_l)\Bigr)$ (Barton, Etheridge and Véber, 2017, Appendix E, p. 71, equation (24), and Appendix D, pp. 69–70).

## Sources

- N. H. Barton, A. M. Etheridge and A. Véber, "The infinitesimal model: Definition, derivation, and
  implications", Theoretical Population Biology 118 (2017), 50–73,
  <https://doi.org/10.1016/j.tpb.2017.06.001>.
