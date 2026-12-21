# Interleaving a sequence with a cofinal sampling of itself

Let $x,y$ be sequences
in a set $X$, let $s:\mathbb N\to\mathbb N$ tend to infinity, and suppose
$y_{2k}=x_k$ and $y_{2k+1}=x_{s(k)}$ for all $k\ge0$. For every filter $\mathcal F$ on $X$,
$y$ tends to $\mathcal F$ if and only if $x$ does, along increasing natural indices.

## Sources

- The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §2.1, Exercise 2.1.20, p. 60, https://www.jirka.org/ra/. The exercise interleaves a real sequence with its square-indexed terms. With indices starting at zero its sampling map is $s(k)=(k+1)^2-1$; arbitrary cofinal sampling and a filter as the target are derived here.
