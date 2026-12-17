# Pushforward measure for a two-source admixture pulse

At a fixed time in the multi-population diffusion model, let $\phi:[0,1]^2\to[0,\infty]$ be a measurable density of derived mutations at frequencies $x_1$ and $x_2$ in populations 1 and 2. Let $\mu$ be the Borel measure with density $\phi$ relative to two-dimensional Lebesgue measure. Fix $f\in[0,1]$. An instantaneous admixture pulse creates population 3 with ancestry fractions $f$ from population 1 and $1-f$ from population 2, retaining both source populations. Set $T_f:[0,1]^2\to[0,1]^3$ by $T_f(x_1,x_2)=(x_1,x_2,fx_1+(1-f)x_2)$ and write $G_f=T_f([0,1]^2)$. Define the post-pulse measure $\nu_f$ on Borel sets $B\subseteq[0,1]^3$ by

$$
\nu_f(B)=\mu(T_f^{-1}(B)).
$$

## Depends on

- [Multi-population diffusion for the joint allele-frequency density](../multipopulation-diffusion-with-migration-and-admixture.md)

## Proof depends on

None.

## Sources

- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, PLoS Genetics 5(10) (2009), e1000695, doi:10.1371/journal.pgen.1000695, Methods, “Diffusion approximation,” equation (2), p. 3.
