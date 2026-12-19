# Integration by vertical sections between two graphs

Let $a\le b$ and $f,g$ be
continuous on $[a,b]$, with $f(x)\le g(x)$ for $a\lt x\lt b$. Let $S$ consist of $(x,y)$ satisfying
$a\lt x\lt b$ and $f(x)\lt y\lt g(x)$. If $h$ is real-valued and Lebesgue integrable on $S$, then
$\int_S h=\int_a^b\int_{f(x)}^{g(x)} h(x,y)\,dy\,dx$. All integrals are Lebesgue integrals;
a nonintegrable inner section contributes zero by convention.

## Sources

- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition 10.5.8, p. 126. The source gives a Riemann integral formula between strictly separated graphs. The Lebesgue integral version under the explicit integrability assumption is derived here.
