# Quadratic bound on a two-point relative entropy

For all reals $\delta$ and $\varepsilon$ with $0 < \delta \le \frac12$ and $0 \le \varepsilon \le 1 - 2\delta$,

$$
\delta \log_2 \frac{\delta}{\delta + \varepsilon} + (1 - \delta) \log_2 \frac{1 - \delta}{1 - \delta - \varepsilon} \le \frac{\varepsilon^2}{\delta \log 2},
$$

where $\log$ is the natural logarithm; equivalently, $\delta \log \frac{\delta}{\delta + \varepsilon} + (1 - \delta) \log \frac{1 - \delta}{1 - \delta - \varepsilon} \le \frac{\varepsilon^2}{\delta}$.

## Remarks

The source's claims beyond the statement above. Lemma 20 reads "For any $0 \le \delta \le \frac12$ and $\varepsilon \le 1 - 2\delta$ we have" this inequality (Appendix E, p. 1598), with no lower bound on $\varepsilon$; its proof shows that the difference of the two sides is nonnegative "for $\delta \le \frac12$ and $0 \le \varepsilon \le \varepsilon_0$", where $\varepsilon_0 = \frac12 - \delta + \frac12\sqrt{1 - 2\delta}$, and that $\varepsilon \le 1 - 2\delta$ implies $\varepsilon \le \varepsilon_0$ (p. 1598). The inequality is stated above for $\varepsilon \ge 0$, the range that proof covers, and for $\delta > 0$, where its right side is defined.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Appendix E, Lemma 20 and its proof, p. 1598.
