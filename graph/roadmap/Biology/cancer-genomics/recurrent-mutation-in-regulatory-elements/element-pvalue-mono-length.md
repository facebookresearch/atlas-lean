# The p-value does not decrease with element length

Let a cohort of $S$ samples have
$n_k$ noncoding single-nucleotide variants called in sample $k$ over regions of interest covering
$n_{\mathrm{cov}}$ base pairs, with $n_k \le n_{\mathrm{cov}}$ for every $k$, so that every
background rate $p_k = n_k / n_{\mathrm{cov}}$ lies in $[0, 1]$. If $n \le n'$, then for every
number $s$ of mutated samples the p-value `elementPValue` of an element of length $n$ is at most
that of an element of length $n'$: each success probability $1 - (1 - p_k)^n$ does not decrease
with the length, and the Poisson-binomial upper tail does not decrease when a success probability
grows.
