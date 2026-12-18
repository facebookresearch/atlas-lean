# Odd Faulhaber coefficients with unshifted column indices

For all natural numbers $k$
and $r$, the Faulhaber coefficient $c_{k,r}$ satisfies

$$c_{k,r} = \sum_{m=r+1}^{k+1} \frac{2^{r+1}}{(2m)!\,m}\,R(k+1,m)\,\mathrm{Ps}_m^{(r+1)}.$$

Here $R(p,m) = \sum_{j=0}^{m}(-1)^j\binom{2m}{j}(m-j)^{2p}$ is the A304330 array and
$\mathrm{Ps}_m^{(s)}$ is the coefficient of $X^s$ in $\prod_{j=0}^{m-1}(X-j(j+1))$.
The sum is empty when $r > k$. This reindexes equation (19) of José L. Cereceda's
*Sums of Powers of Integers and the Sequence A304330*.
