# Ascertainment-conditioned likelihood-ratio statistic for the standard neutral spectrum

**Definition (Nielsen, Hubisz and Clark, Theory and Methods, Equation 1 and Hypothesis testing and confidence intervals, Equation 14 and the following paragraph).** Let $n\ge 2$ and $S\ge 1$ be integers, giving the number of chromosome copies per sample and the number of independent loci. At locus $i$, let $X_i$ be the derived count before ascertainment, $A_i$ the event that the locus passes ascertainment, and $x_i\in\{1,\ldots,n-1\}$ the observed derived count. Let $a_i(y)\in[0,1]$ be the probability that the fixed ascertainment protocol retains locus $i$ when its derived count is $y$. Over the spectrum simplex

$$\Delta=\left\{P=(p_1,\ldots,p_{n-1}):p_y\ge 0\text{ for all }y,\ \sum_{y=1}^{n-1}p_y=1\right\},$$

where $p_y=\Pr(X_i=y\mid P)$, define the likelihood on the part of $\Delta$ where every denominator is positive:

$$L(P)=\prod_{i=1}^{S}\Pr(X_i=x_i\mid A_i,P)=\prod_{i=1}^{S}\frac{p_{x_i}a_i(x_i)}{\sum_{y=1}^{n-1}p_y a_i(y)}.$$

The standard neutral equilibrium coalescent spectrum is $P_c=(p_{c,1},\ldots,p_{c,n-1})\in\Delta$, with

$$p_{c,x}=\frac{1/x}{\sum_{j=1}^{n-1}1/j},\qquad 1\le x\le n-1.$$

Suppose $L(P_c)$ is defined and positive, and $L$ attains its maximum on its domain at $\widehat P$. Then $L(\widehat P)\ge L(P_c)>0$, and twice the log likelihood ratio for testing the fit of $P_c$ is

$$T=2\log\!\left(\frac{L(\widehat P)}{L(P_c)}\right),$$

where $\log$ is the natural logarithm. Both likelihoods condition on the same ascertainment protocol; only the spectrum changes.

## Depends on

- [Ascertainment conditioning in site-frequency likelihoods](ascertainment-conditioning.md)

## Sources

- R. Nielsen, M. J. Hubisz and A. G. Clark, *Reconstituting the frequency spectrum of ascertained single-nucleotide polymorphism data*, Genetics 168 (2004), 2373–2382, Theory and Methods, Equation 1 and Hypothesis testing and confidence intervals, Equation 14 and the immediately following likelihood-ratio paragraph. <https://doi.org/10.1534/genetics.104.031039>
