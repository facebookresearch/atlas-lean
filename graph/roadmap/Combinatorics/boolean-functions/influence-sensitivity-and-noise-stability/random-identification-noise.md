# Independent noise from random variable identifications

Fix a sign-valued function
on $n$ bits and a positive bucket count $m$. For each assignment of input coordinates to
buckets and each vector of sign changes, identify all input variables in the same bucket,
with the supplied sign changes. If every resulting $m$-variable function has total influence
at most $A$, then flipping each original bit independently with probability $1/m$ changes
the output with probability at most $A/m$ under the uniform input law. Total influence is
the sum, over coordinates, of the probability that flipping that coordinate changes the sign.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorem 5.35, pp. 131–132, bounds noise sensitivity for a class closed under sign changes and variable identification at $0<\delta\le1/2$. Its proof treats reciprocal noise. The single-function statement with the supplied influence bound on its identifications, including one bucket, is proved here.
