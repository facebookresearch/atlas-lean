# Hidden-birth series terms

For rates $\lambda>0$ and $\mu\ge0$, an age $x\ge0$ and a length $z\ge0$, the terms $h^{(x)}_n(z)$, for $n\ge0$, are defined by recursion on $n$:

$$h^{(x)}_0(z)=N(z),\qquad h^{(x)}_{n+1}(z)=\int_{[0,z]}2\lambda\,N(s)\,E(x+z-s)\,h^{(x)}_n(z-s)\,ds,$$

where $N$ is the no-event factor, $E$ is the extinction probability of the linear birth–death process with these rates, and the integral is over the interval $[0,z]$ with respect to Lebesgue measure.

The same recursion is used for all real $\lambda$, $\mu$, $x$ and $z$, with the interval $[0,z]$ empty when $z<0$. Outside the domain above, $E$ stands for its closed formula, which is not a probability at negative times.
