# Anchored empirical-process deviation under bracketing entropy

**Lemma (van de Geer, as stated by Mammen–Tsybakov, §3, Lemma 1).** Let $P$ be a probability measure on a measurable space $(S,\mathcal A)$, and let $\mathcal H$ be a uniformly bounded class of real-valued measurable functions on $S$. Assume also that $\mathcal H$ is pointwise measurable: it has a countable subclass such that every $h\in\mathcal H$ is a pointwise limit of a sequence from that subclass. For $\delta>0$, let $H_B(\delta)$ be the logarithm of the least number of $L^2(P)$ brackets of width at most $\delta$ that cover $\mathcal H$. A bracket has measurable endpoints $l,u\in L^2(P)$ with $l\le u$ pointwise, contains the functions $h$ with $l\le h\le u$ pointwise, and has width $\|u-l\|_{L^2(P)}$. Suppose that $H_B(\delta)\le A\delta^{-\nu}$ for all sufficiently small $\delta>0$, for some $A>0$ and $0<\nu<2$.

Fix $h_0\in\mathcal H$. There are constants $D_1,D_2>0$, independent of $n$ and $x$, such that for every integer $n\ge 1$, every i.i.d. sample $Z_1,\ldots,Z_n$ with distribution $P$, and every $x\ge 1$, the following inequality holds, where $P_n a=n^{-1}\sum_{i=1}^n a(Z_i)$ and $Pa=\int a\,dP$ for an integrable function $a$:

$$
\Pr\!\left\{\sup_{h\in\mathcal H}
\frac{\sqrt n\,(P_n-P)(h-h_0)}{\bigl(\max\{\|h-h_0\|_{L^2(P)},n^{-1/(2+\nu)}\}\bigr)^{1-\nu/2}}>D_1x\right\}\le D_2 e^{-x}.
$$

## Sources

- E. Mammen and A. B. Tsybakov, *Smooth discrimination analysis*, Annals of Statistics 27(6) (1999), §3, p. 1818, Lemma 1, (24)–(25), credited there to van de Geer (1998), Lemma 5.13. <https://doi.org/10.1214/aos/1017939240>
