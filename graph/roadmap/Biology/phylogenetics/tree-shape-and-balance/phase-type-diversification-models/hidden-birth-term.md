# Hidden-birth series terms

For rates $\lambda$ and $\mu$ and a real age $x$, the terms $h^{(x)}_n(z)$, for $n\ge0$ and real $z$, are defined by recursion on $n$:

$$h^{(x)}_0(z)=N(z),\qquad h^{(x)}_{n+1}(z)=\int_{[0,z]}2\lambda\,N(s)\,E(x+z-s)\,h^{(x)}_n(z-s)\,ds,$$

where $N$ is the no-event factor, $E$ is the extinction probability of the linear birth–death process with these rates, and the integral is over the interval $[0,z]$ (empty when $z<0$) with respect to Lebesgue measure.
