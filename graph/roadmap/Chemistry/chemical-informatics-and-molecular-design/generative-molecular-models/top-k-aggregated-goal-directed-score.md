# Top-$k$ aggregated goal-directed score

A goal-directed generator is judged on its best molecule and on the quality of its best hundred at once. The aggregate averages the top-1, top-10 and top-100 means, so a single lucky hit cannot carry a model.

For any real numbers $s_1, s_2, \dots, s_{100}$, in any order, the aggregated benchmark score is

$$
S = \frac{1}{3}\left( s_1 + \frac{1}{10}\sum_{i=1}^{10} s_i + \frac{1}{100}\sum_{i=1}^{100} s_i \right) .
$$

In the benchmark, the $s_i$ are the scores, each in $[0,1]$, of a generator's hundred best proposals under a fixed scoring function, listed so that $s_1 \ge s_2 \ge \dots \ge s_{100}$; the definition above neither sorts nor selects them, and does not require them to lie in $[0,1]$.

## Context

Undergraduate to graduate; a benchmark aggregation rule from Brown, Fiscato, Segler and Vaucher, reported by the goal-directed generators and genetic algorithms of this chapter.

## Sources

- Nathan Brown, Marco Fiscato, Marwin H. S. Segler and Alain C. Vaucher, *GuacaMol: Benchmarking Models for de Novo Molecular Design*, Journal of Chemical Information and Modeling 59 (2019) 1096–1108, Appendix 8.3.1, eq. (4), the top-1, top-10 and top-100 aggregation (arXiv v2 numbering). DOI [10.1021/acs.jcim.8b00839](https://doi.org/10.1021/acs.jcim.8b00839), arXiv:[1811.09621v2](https://arxiv.org/abs/1811.09621v2).
