# Commitment term of the tuned budget

For a natural number $n$ and a real number
$\Delta > 0$, let $m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\}$,
where $\lceil x \rceil_+$ is the least natural number $k$ with $x \le k$ and $\log$ is the
natural logarithm with $\log 0 = 0$. Then

$$n \Delta \exp(-\frac{m \Delta^2}{4}) \le \frac{4}{\Delta},$$

including the case $n = 0$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401; pages of the authors' online edition, https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.4), p. 93, Eq. (6.5), p. 93, and Eq. (6.6), p. 93 (state the bound (6.4), the choice (6.5) of $m$ and, for it, the regret bound (6.6)); the source does not state this inequality separately.
