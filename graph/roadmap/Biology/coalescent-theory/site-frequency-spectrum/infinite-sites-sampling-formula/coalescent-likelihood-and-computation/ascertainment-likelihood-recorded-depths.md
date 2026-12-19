# Ascertainment likelihood with recorded discovery depths

**Lemma (Nielsen, Hubisz and Clark, Theory and Methods, Case 2, recorded-depth paragraph).** Let $S\ge 1$ and $n\ge 2$ be integers, giving the number of loci and the number of chromosome copies in each final sample. Fix integer discovery depths $d_i$ with $2\le d_i\le n$ for $1\le i\le S$. Let $P=(p_1,\ldots,p_{n-1})$ be a probability distribution on $\{1,\ldots,n-1\}$, so $p_y\ge 0$ and $\sum_{y=1}^{n-1}p_y=1$. Before ascertainment, conditional on the fixed depths, the derived counts $X_1,\ldots,X_S$ are independent and $\Pr(X_i=y\mid d_i,P)=p_y$. Discovery is performed independently across loci: at locus $i$ the panel is a uniform subset of $d_i$ copies of the final sample, and the locus is retained precisely when the panel contains both allelic types.

For integer $2\le d\le n$ and $1\le y\le n-1$, the retention probability at fixed depth $d$ and count $y$ is

$$a_d(y)=1-\frac{\binom{y}{d}+\binom{n-y}{d}}{\binom{n}{d}},$$

where $\binom{j}{d}=0$ for $j<d$. Each $a_d(y)$ is positive because some panel of size $d$ contains both types. Thus for observed derived counts $x_1,\ldots,x_S\in\{1,\ldots,n-1\}$, the likelihood conditional on retention of all $S$ loci at their recorded depths is

$$L(P)=\prod_{i=1}^{S}\frac{p_{x_i}a_{d_i}(x_i)}{\sum_{y=1}^{n-1}p_y a_{d_i}(y)}.$$

Each denominator is positive and uses the depth of its own locus.

## Depends on

- [Ascertainment conditioning in site-frequency likelihoods](ascertainment-conditioning.md)

## Sources

- R. Nielsen, M. J. Hubisz and A. G. Clark, *Reconstituting the frequency spectrum of ascertained single-nucleotide polymorphism data*, Genetics 168 (2004), 2373–2382, Theory and Methods, Equations 1–2 and Case 2, paragraph on varying depth recorded at each locus. <https://doi.org/10.1534/genetics.104.031039>
