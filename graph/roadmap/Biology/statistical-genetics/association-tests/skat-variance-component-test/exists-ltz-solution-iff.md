# Solutions of the skewness and kurtosis matching equations

For real $u > 0$ and $v > 0$,
there are real $d$ and $\delta$ with $d + 2\delta > 0$, $\delta > 0$,
$(d + 3\delta)/(d + 2\delta)^{3/2} = u$ and $(d + 4\delta)/(d + 2\delta)^2 = v$ if and only if
$v < u^2$.

## Sources

- Zhang, Shen and Wu (2022), Section 2.3 (p. 7 of arXiv:2005.00905v2), which credits to Liu, Tang and Zhang (2009) the condition $c_3^2 > c_4 c_2$ as necessary and sufficient for the skewness and kurtosis matching to have a solution $(d, \delta)$. There $c_k = \operatorname{tr}((A\Sigma)^k) + k\,\mu^\top (A\Sigma)^{k-1} A \mu$ for $Q = X^\top A X$ with $X \sim \mathcal N(\mu, \Sigma)$, the $k$-th cumulant of $Q$ divided by $2^{k-1}(k-1)!$: the source's eq. (4) (p. 4) writes $c_k$ for the cumulant itself, but only with these $c_k$ does the condition become the source's form of it for centered variables. With $u = c_3/c_2^{3/2}$ and $v = c_4/c_2^2$ the condition reads $v < u^2$. This form of the equations, with $d + 2\delta > 0$ and $\delta > 0$, and its proof are given here.
