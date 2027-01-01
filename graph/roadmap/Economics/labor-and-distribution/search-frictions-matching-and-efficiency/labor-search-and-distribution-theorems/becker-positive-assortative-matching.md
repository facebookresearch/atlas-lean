# Becker supermodularity and positive assortative matching

In a frictionless transferable-utility matching market, stable assignments maximize total output, and they are positively assortative under strictly supermodular output and negatively assortative under strictly submodular output. Under the weak inequalities such an assignment is among the maximizers, but others can be too.

**Setting.** There are $n\ge2$ agents on each side with types $x_1<\dots<x_n$ and $y_1<\dots<y_n$, and a pair produces $f(x_i,y_j)\in\mathbb{R}$. An outcome is a bijection $\sigma$ with payoffs $(u_i)$, $(v_j)$ satisfying $u_i+v_{\sigma(i)}=f(x_i,y_{\sigma(i)})$; it is stable if $u_i+v_j\ge f(x_i,y_j)$ for all $i,j$.

**Theorem (Becker 1973).** A bijection is part of a stable outcome if and only if it maximizes $\sum_if(x_i,y_{\sigma(i)})$. If $f$ is strictly supermodular, the unique maximizer is the positively assortative assignment $\sigma(i)=i$; if $f$ is strictly submodular, it is the negatively assortative assignment

$$
\sigma(i)=n+1-i.
$$

Under weak supermodularity the positively assortative assignment is among the maximizers.

## Depends on

- [Assignment economy of worker skills to jobs](skill-job-assignment-economy.md)

## Proof depends on

None.

## Sources

- [Becker (1973), A Theory of Marriage: Part I, Journal of Political Economy 81, 813-846](https://doi.org/10.1086/260084)
