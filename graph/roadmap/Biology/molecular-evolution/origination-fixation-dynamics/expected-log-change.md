# Expected change of the log size

For a measure $\nu$ on the sizes $\mathbb N$ and a size
$s$, `expectedLogChange ν s` is $\int \log x \, d\nu(x) - \log s$, with $\log 0$ read as $0$, as
in the source's Remark 1, and the integral read as $0$ when $\log$ is not integrable against
$\nu$. When $\nu$ is the law of $S_{n+1}$ given $S_n = s$, this is
$\Delta(s) = \mathbb E[\log S_{n+1} \mid S_n = s] - \log s$.

## Sources

- S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014) 2249–2291, PMC4153982, Property 1 (the jump $\Delta(s)$ in logarithmic scale) and Appendix 1, Remark 1 ($\log 0 = 0$) (not read; unverified).
