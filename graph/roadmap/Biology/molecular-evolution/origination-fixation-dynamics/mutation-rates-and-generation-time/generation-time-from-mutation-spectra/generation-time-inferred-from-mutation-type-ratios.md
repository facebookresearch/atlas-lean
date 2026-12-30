# Generation time inferred from mutation-type ratios

Let $G_p,G_m$ be the father's and mother's ages at conception. For mutation type $k$, write the paternal and maternal means as $\beta_p^k G_p + \alpha_p^k$ and $\beta_m^k G_m + \alpha_m^k$. All ages, slopes and intercepts are real. At ages where the four means for types $1,2$ are nonnegative, suppose the corresponding de novo mutation counts $X_p^k,X_m^k$ on a common measure space have Poisson laws with these means. No independence is required. The expected count per generation is

$$\mathbb E[X_p^k+X_m^k] = C_k(G_p,G_m) := (\beta_p^k G_p + \alpha_p^k) + (\beta_m^k G_m + \alpha_m^k).$$

The ratio of the two expected counts, not the expectation of a random ratio, is therefore

$$\rho_{1,2}(G_p, G_m) = \frac{(\beta_p^1 G_p + \alpha_p^1) + (\beta_m^1 G_m + \alpha_m^1)}{(\beta_p^2 G_p + \alpha_p^2) + (\beta_m^2 G_m + \alpha_m^2)} .$$

The algebraic formulas for $C_k$ and $\rho_{1,2}$ apply to arbitrary real inputs, with division by zero defined to give zero. Given a real observed ratio $R$ of the two types among polymorphisms that arose in some past time window, at ages with $C_2(G_p,G_m)>0$ the equation $\rho_{1,2}(G_p,G_m)=R$ is equivalent to the **linear** constraint

$$(\beta_p^1 - R\beta_p^2)\,G_p + (\beta_m^1 - R\beta_m^2)\,G_m = R(\alpha_p^2 + \alpha_m^2) - (\alpha_p^1 + \alpha_m^1).$$

If paternal and maternal ages co-vary with a fixed ratio $\gamma$, $G_p = \gamma G_m$, the constraint and $G_p = \gamma G_m$ have the unique solution

$$G_m = \frac{R(\alpha_p^2 + \alpha_m^2) - (\alpha_p^1 + \alpha_m^1)}{\gamma(\beta_p^1 - R\beta_p^2) + (\beta_m^1 - R\beta_m^2)}, \qquad G_p = \gamma G_m,$$

whenever the denominator in this solution is nonzero. The relation $G_p=\gamma G_m$ is imposed for any real $\gamma$, including at $G_m=0$.

For a fixed $\gamma$, changing generation time alone varies all ratios with the same parameter $G_m$. Consider a second pair of types $3,4$ with observed ratio $R'$; the types need not be distinct. Let $m_{12}$ and $m_{34}$ denote the maternal ages given by the formula above for the two pairs, assuming both solution denominators are nonzero. Let $A\subseteq\mathbb R^2$ be any set of plausible parental ages. If some $(\gamma G_m,G_m)\in A$ gives both observed ratios with $C_2,C_4>0$ at those ages, then

$$m_{12}=m_{34}\quad\text{and}\quad (\gamma m_{12},m_{12})\in A.$$

Thus incompatible implied ages, or implied ages outside the plausible range, rule out generation-time change alone at that fixed age ratio.

## Remarks

The source's claims beyond the statement above. Gao et al. estimated the parental-age effects from de novo mutations in Icelandic trios (slopes $\beta$ and intercepts $\alpha$ estimated by maximum likelihood from parent–offspring trios; for example, if both parents reproduce at $40$ rather than $20$ years, the non-CpG C>T/C>A and non-TpG T>C/T>G ratios fall by $9.4\%$ and $7.5\%$ while C>G/T>A rises by $11.9\%$), took ratios of polymorphisms in age bins of the 1000 Genomes CEU sample, and solved these equations for $\gamma \in \{0.8, 1, 1.1, 1.2\}$, propagating uncertainty by bootstrap resampling of trios. The implied ages were mutually inconsistent across mutation types: the T>C/T>G ratio required generation times above $40$ years, while the peak of the C>T/C>A ratio around $238$–$887$ generations ago required average reproductive ages below $20$ years. They conclude that plausible changes in generation time cannot jointly explain the evolution of the human mutation spectrum, leaving a role for genetic modifiers or environmental exposures.

## Sources

- Z. Gao, Y. Zhang, N. Cramer, M. Przeworski, P. Moorjani, "Limited role of generation time changes in driving the evolution of the mutation spectrum in humans", eLife 12 (2023), e81188, <https://doi.org/10.7554/eLife.81188> (PMC10014080), Results (Figures 3–4) and Methods, "Quantification of parental age effects on DNM counts and ratios" and "Inference of generation time corresponding to the observed polymorphism ratios".
