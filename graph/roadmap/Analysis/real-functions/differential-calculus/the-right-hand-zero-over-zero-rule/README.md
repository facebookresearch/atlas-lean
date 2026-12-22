# The right-hand zero-over-zero rule

Let $a<b$ be real. Suppose $f,g:ℝ→ℝ$ have derivatives $u(x),v(x)$ at each $x∈(a,b)$ and $v(x)≠0$ throughout that interval. Assume $f$ and $g$ both tend to zero as $x↓a$. L’Hôpital’s rule here is a statement about an arbitrary filter $L$ on $ℝ$: if $u(x)/v(x)$ tends to $L$ as $x↓a$, then so does $f(x)/g(x)$. Division is total, with $y/0=0$ for every real $y$. No derivative at $a$ is required.

## Idea

A Cauchy mean-value argument compares the ratio of two changes to a derivative ratio at an intermediate point. No value of either quotient at the endpoint is needed.

## Statements

- [A derivative-ratio limit transfers to the quotient](a-derivative-ratio-limit-transfers-to-the-quotie.md) (`HasDerivAt.lhopital_zero_right_on_Ioo`)
