# Laplace limit of the Erlang C integral

Fix $\beta>0$. For real $a>0$ put $s=a+\beta\sqrt a$. Then

$$
\lim_{a\to\infty}\int_0^\infty ax(1+x)^{s-1}e^{-ax}\,dx
=1+\beta\frac{\Phi(\beta)}{\varphi(\beta)},
$$

where $\varphi(v)=e^{-v^2/2}/\sqrt{2\pi}$ and $\Phi(v)=\int_{-\infty}^v\varphi(t)\,dt$.

## Depends on

- [Standard normal CDF](../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Sources

- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, [“A lower bound for the Erlang C formula in the Halfin–Whitt regime”](https://doi.org/10.1007/s11134-011-9244-z), *Queueing Systems* 68 (2011), 361–363, p. 362, equations (3) and (5): the limiting value and the reciprocal integral.
- The same authors, [“Refining Square-Root Safety Staffing by Expanding Erlang C”](https://doi.org/10.1287/opre.1110.0991), *Operations Research* 59 (2011), 1512–1522. Equation (2.5) in the [authors’ text](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf) gives the reciprocal integral for all real $s>a>0$; §2.2, Theorem 3 gives the fixed-$\beta$ expansion of $C(s,a)$ as $a\to\infty$. In the authors’ text, §6.2, equation (6.5) gives the expansion for the reciprocal delay probability.
