# Exact parity list size for a binary quadratic phase

Let $f$ be a sign table on $n$ bits such that for every shift $y$ the function
$x\mapsto f(x)f(xy)$ is a signed parity, where multiplication of words means multiplying
their signs coordinatewise. This is the translation-derivative condition of a quadratic
phase. Let $R$ be the directions where that derivative is constant over all $x$. Each
nonzero uniform parity correlation has square $|R|/2^n$. In particular the number of
parities having nonzero correlation with $f$, times $|R|$, is exactly $2^n$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Propositions 6.27–6.28, p. 152, concern preservation of bentness; Proposition 6.50, p. 162, gives the degree drop under translation differences. Exercise 6.19, p. 165, asks for a bentness characterization from quadratic normal form. The exact parity list size under the translation-derivative hypothesis is proved here.
