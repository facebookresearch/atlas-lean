# Exploration budget of explore-then-commit with two arms

For a natural number $n$ (the
horizon) and a real number $\Delta$ (the suboptimality gap), the natural number

$$m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\},$$

where $\lceil x \rceil_+$ is the least natural number $k$ with $x \le k$ (it is $0$ for
$x \le 0$), $\log$ is the natural logarithm with $\log 0 = 0$, and $4 / \Delta^2 = 0$ for
$\Delta = 0$. For $n = 0$ or $\Delta = 0$ this gives $m = 1$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401; pages of the authors' online edition, https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.5), p. 93 (states the choice $m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil\}$ for two arms with gap $\Delta$ and horizon $n$); here the ceiling is taken in the natural numbers, and the formula is extended to $n = 0$ and $\Delta = 0$ by the conventions above.
