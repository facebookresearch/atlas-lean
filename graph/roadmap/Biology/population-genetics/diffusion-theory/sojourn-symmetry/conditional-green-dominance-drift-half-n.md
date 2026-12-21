# Sojourn densities conditioned on fixation are even in the selection coefficient

For real
$c$, consider the diffusion on $[0, 1]$ with drift $c\,x(1-x)$ and variance $x(1-x)$: the
semidominant case $h = 1/2$ of the drift $2c\,x(1-x)(h + (1-2h)x)$ of an allele whose genotypes
with zero, one and two copies have fitnesses $1$, $1 + hs$, $1 + s$, with $c = Ns$ and time in
units of $2N$ generations. Write $S_c(q) = \int_0^q e^{-2cy}\,dy$ for its scale function,
$u_c(q) = S_c(q)/S_c(1)$ for its fixation probability,

$$G_c(p, x) =
  \frac{2\,S_c(\min\{p, x\})\,\bigl(S_c(1) - S_c(\max\{p, x\})\bigr)}{S_c(1)\,x(1-x)\,e^{-2cx}}$$

for its Green's function and $G^*_c(p, x) = G_c(p, x)\,u_c(x)/u_c(p)$ for its sojourn density
conditioned on fixation. Then $G^*_{-c}(p, x) = G^*_c(p, x)$ for all $p, x \in (0, 1)$.

Source's version: for semidominant mutations, conditional on fixation, the time spent in a given
interval of allele frequency is the same for the selection coefficients $+s$ and $-s$.

## Sources

- derived here, for every starting frequency $p$. The source's version is stated, citing T. Maruyama and M. Kimura, Evolution 28 (1974) 161–163, by P. Johri, B. Charlesworth, E. K. Howell, M. Lynch and J. D. Jensen, "Revisiting the notion of deleterious sweeps", Genetics 219(3) (2021) iyab094, read in the version on PubMed Central (PMC9101445) (Methods, section "Reduction in diversity due to a single sweep").
