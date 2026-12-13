# The shallow lake model

In the shallow lake model of Mäler, Xepapadeas and de Zeeuw, let $n\ge1$ be the number of communities. At each time $t\ge0$, community $i$ chooses a phosphorus loading $a_i(t)\ge0$, with total $a(t)=\sum_{i=1}^n a_i(t)$. For $b>0$, [a dynamic path](../shallow-lake-model.md) has nonnegative normalized phosphorus stock $x(t)$ in the lake's algae, and satisfies, for every $t\ge0$,

$$
\dot x(t)=a(t)-b x(t)+\frac{x(t)^2}{x(t)^2+1},\qquad x(0)=x_0\ge0.
$$

Time derivatives are taken on $[0,\infty)$, using the right derivative at zero. The coefficient $b$ combines phosphorus loss and internal recycling. For $s,r,m>0$, nonnegative physical stock $P$ and loading $L$, the dimensional drift is $L-sP+rP^2/(P^2+m^2)$. If $P$ has this derivative at $t$, put $\tau=rt/m$, $x(\tau)=P(t)/m$, $a(\tau)=L(t)/r$ and $b=sm/r$. Then $dx/d\tau=(dP/dt)/r=a-bx+x^2/(x^2+1)$.

For $b>0$, a static state has nonnegative stock and nonnegative constant individual loadings with $a-bx+x^2/(x^2+1)=0$. Neither the dynamic nor the static condition holds for $b\le0$.

Zero loading is allowed in the state equation. For $c>0$, $x\ge0$ and strictly positive own loading $a_i$, community $i$'s welfare flow is $\ln a_i-cx^2$: the logarithmic term values the lake as a waste sink, and the quadratic cost represents lost ecological services. For $c,\rho>0$, with stock and all loadings nonnegative on $[0,\infty)$, a real number $W_i$ is the community's discounted welfare exactly when its own loading is strictly positive at every time, the discounted flow is Lebesgue-integrable on that interval, and

$$
W_i=\int_0^\infty e^{-\rho t}\bigl(\ln a_i(t)-cx(t)^2\bigr)\,dt.
$$

## Sources

- K.-G. Mäler, A. Xepapadeas and A. de Zeeuw, "The economics of shallow lakes", *Environmental and Resource Economics* 26(4):603–624, 2003, <https://doi.org/10.1023/B:EARE.0000007351.99227.42>; published version (repository scan of the journal article), read from page images: Section 2, equations (1)–(2); Section 3, the welfare function and problems (3) and (5); Section 4, equation (7).
