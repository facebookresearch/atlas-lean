# Expected additive fraction at a locus with dominance

**Setting.** A biallelic locus has genotypic values $+a$, $d$, $-a$ for $CC$, $Cc$, $cc$, Hardy–Weinberg proportions and frequency $p$ of $C$. Then

$$V_A(p) = 2p(1-p)\,[a + d(1-2p)]^2,\qquad V_D(p) = 4p^2(1-p)^2d^2,\qquad V_G = V_A + V_D .$$

For a distribution of $p$ across loci with expectation $\mathbb E$, write $\eta^2 = \mathbb E V_A/\mathbb E V_G$, the ratio of the expected variances.

**Proposition.** Assume $a^2 + d^2 > 0$.

1. *Uniform distribution* $f(p) = 1$ on $[0,1]$:

$$\mathbb E V_A = \frac{a^2}{3} + \frac{d^2}{15},\qquad \mathbb E V_D = \frac{2d^2}{15},\qquad \eta^2 = 1 - \frac{2d^2}{5a^2 + 3d^2}.$$

2. *Truncated neutral distribution.* For an integer $N \ge 2$ let $\epsilon = \tfrac1{2N}$, $K_N = \ln\frac{1-\epsilon}{\epsilon}$ and $f_N(p) = \dfrac{1}{2K_N\,p(1-p)}$ on $[\epsilon, 1-\epsilon]$. Then $f_N$ is a probability density on $[\epsilon, 1-\epsilon]$: it is nonnegative and integrable there, with total mass $1$. Writing $\mathbb E_N$ for the expectation under $f_N$ and $\eta_N^2$ for the corresponding ratio, as $N \to \infty$:

$$\frac{K_N}{\ln(2N)} \to 1,\qquad K_N\,\mathbb E_N V_A \to a^2 + \frac{d^2}{3},\qquad K_N\,\mathbb E_N V_D \to \frac{d^2}{3},\qquad \eta_N^2 \to 1 - \frac{d^2}{3a^2 + 2d^2}.$$

3. *Complete dominance* ($d = a$): $V_A/V_G = 2/3$ at $p = 1/2$, $\eta^2 = 3/4$ under the uniform distribution, $\eta_N^2 \to 4/5$ as $N \to \infty$, and $V_A(p)/V_G(p) \to 1$ as $p \to 0$ with $0 < p < 1$.

4. *Pure overdominance* ($a = 0$): $V_A(p)/V_G(p) \to 1$ as $p \to 0$ and as $p \to 1$, with $0 < p < 1$.

## Remarks

The source's claims beyond the statement above.

Hill, Goddard and Visscher, Model, "Gene Frequency Distributions": "To standardise the distribution, with population size $N$ assumed to be large, note that" … "where $K\sim\ln(2N)$."

Hill, Goddard and Visscher, Model, "Genotypic Values", "Single Locus with Arbitrary Dominance": "For the ‘U’-distribution, assuming $N$ is large, and ignoring terms of $O(1/N)$, the integrals simplify to" $\mathbb E(V_A)\sim(a^2+d^2/3)/K$, $\mathbb E(V_D)\sim d^2/(3K)$ "and" $\mathbb E(V_A)/\mathbb E(V_G)=1-d^2/(3a^2+2d^2)$.

## Expansion

Statement prerequisites:

- [Additive variance at a biallelic locus](../../../../genetic-values-and-variance-decomposition/fisher-s-decomposition-of-genetic-variance/add-var-biallelic.md)
- [Dominance variance at a biallelic locus](../../../../genetic-values-and-variance-decomposition/fisher-s-decomposition-of-genetic-variance/dom-var-biallelic.md)
- [Fisher's variance decomposition](../../../../genetic-values-and-variance-decomposition/fisher-s-decomposition-of-genetic-variance/gen-var-eq-add-var-add-dom-var.md)

## Sources

- W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly additive genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008, Model ("Gene Frequency Distributions"; "Genotypic Values", "Single Locus with Arbitrary Dominance") and Results/Discussion ("Single Locus Model"), <https://doi.org/10.1371/journal.pgen.1000008> (PMC2265475).
