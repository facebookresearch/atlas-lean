# Moving-average chromosomal expression profile

For one cell $i$, let $y_{ig}$ be its expression at gene $g$ on the same scale as the
observations $r_{jg}$ in a finite reference panel $J$ of normal tissue samples. For
$m=|J|$, set

$$
\mu_g=\frac{1}{m}\sum_{j\in J} r_{jg},\qquad
v_g=\frac{1}{m}\sum_{j\in J}(r_{jg}-\mu_g)^2.
$$

Both divisors are $m$, not $m-1$. Division by zero here gives zero, so an empty panel
retains no genes. In general, retain exactly the genes with $v_g>0$, and set $z_{ig}=(y_{ig}-\mu_g)/\sqrt{v_g}$ for these genes.
In particular, a gene with zero reference standard deviation is excluded before assigning
ranks; it does not occupy a rank with a score of zero.

Take a finite set of chromosomes. For each chromosome $c$, list its retained genes
$g_{c,0},\ldots,g_{c,n_c-1}$ in nondecreasing order of start coordinate. The lists enumerate
all retained genes exactly once on their annotated chromosomes, and ties in coordinates may
be ordered either way.

For a nonnegative integer window size $w$, write $h=\lfloor(w-1)/2\rfloor$ when $w>0$.
The set $P$ of valid positions consists of pairs $(c,t)$ with $0\leq t<n_c$, $w>0$,
$h\leq t$, and $t-h+w\leq n_c$. At a valid position the raw window average is

$$
A_i(c,t)=\frac{1}{w}\sum_{j=0}^{w-1}z_{i,g_{c,t-h+j}}.
$$

The window stays within chromosome $c$ and is never shortened or padded at its ends.
It has the same number of ranks on either side of $t$ when $w$ is odd and one more rank
after $t$ than before it when $w$ is even.

The **moving-average chromosomal expression profile** is defined only at positions in $P$:

$$
s_i(c,t)=A_i(c,t)-\frac{1}{|P|}\sum_{(b,u)\in P}A_i(b,u).
$$

The mean is taken for the same cell over all valid positions across chromosomes, weighting
each position equally, not each chromosome equally. If there are no valid positions, the
profile has no values.

## Related topics

- [Mean of the centered profile](../../expect-centered-profile.md)
- [Invariance under an equal shift of all retained scores](../../centered-profile-add-const.md)
- [Window-mean variance under unit-variance and zero-covariance assumptions](../../sample-var-moving-average.md)

## Sources

- W. Chung et al., [Single-cell RNA-seq enables comprehensive tumour and immune cell profiling in primary breast cancer (Methods, “Copy number inference from RNA-seq data”)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5424158/#sec13), *Nature Communications* 8, 15081 (2017), [DOI](https://doi.org/10.1038/ncomms15081). The study used normal breast tissue on the $\log_2(\mathrm{TPM}+1)$ scale, sorted genes by chromosome and start, used windows of 150 genes, and centered across genes. The variance divisor, zero-variance exclusion, full-window bounds and offset, and exact centering set above specify the Lean model; the Methods do not specify those conventions in this detail.
