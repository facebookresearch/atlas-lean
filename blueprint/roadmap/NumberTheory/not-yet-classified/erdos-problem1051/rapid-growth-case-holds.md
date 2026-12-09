# Rapid growth case of Erdős Problem 1051, as a statement

This is `rapidGrowthCase`: for every
strictly increasing sequence of integers $a$ such that $a(n+1) \ge C\,a(n)^2$ for some $C > 0$ and
every $n$, the sum $\sum_{n} \frac{1}{a(n)\,a(n+1)}$ (`ErdosSeries a`) is irrational.

As of 7 December 2026, Erdős Problems, Problem 1051 (erdosproblems.com/1051), reports (as of 28
November 2026) that “[i]n [Er88c] Erdős notes this is true if $a_n\to \infty$ 'rapidly'”, and K.
Barreto, J. Kang, S.-H. Kim, V. Kovač and S. Zhang, “Irrationality of rapidly converging series: a
problem of Erdős and Graham”, Bull. London Math. Soc. 58(8) (2026), e70457, state in their abstract
(text of arXiv:2601.21442v3): “we show that the double exponential growth condition
$\limsup_{n\to\infty}a_n^{1/\phi^n}=\infty$ for a strictly increasing sequence of positive
integers $\{a_n\}_{n=1}^\infty$ is sufficient for the series $\sum_{n=1}^\infty 1/(a_n a_{n+1})$ to
have an irrational sum; here $\phi$ denotes the golden ratio.” This Lean statement is not settled
by the sources quoted here.

## Sources

- K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging series: a problem of Erdős and Graham, arXiv:2601.21442v3 (2026), https://arxiv.org/abs/2601.21442v3, published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457; T. Feng et al., Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős problems, arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős Problems #1051, https://www.erdosproblems.com/1051.
