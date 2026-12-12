# Top-$k$ aggregated goal-directed score

A goal-directed generator is judged on its best molecule and on the quality of its best hundred at once. The aggregate averages the top-1, top-10 and top-100 means, so a single lucky hit cannot carry a model.

Let a generator supply at least one hundred proposals and let $s_1 \ge s_2 \ge \dots \ge s_{100}$ be the scores of its hundred best under a fixed scoring function with values in $[0,1]$. The aggregated benchmark score is

$$
S = \frac{1}{3}\left( s_1 + \frac{1}{10}\sum_{i=1}^{10} s_i + \frac{1}{100}\sum_{i=1}^{100} s_i \right) .
$$

## Context

Undergraduate to graduate; a benchmark aggregation rule from Brown, Fiscato, Segler and Vaucher, reported by the goal-directed generators and genetic algorithms of this chapter.

## Sources

- Nathan Brown, Marco Fiscato, Marwin H. S. Segler and Alain C. Vaucher, *GuacaMol: Benchmarking Models for de Novo Molecular Design*, Journal of Chemical Information and Modeling 59 (2019) 1096–1108, Appendix, goal-directed implementation details (the top-1, top-10 and top-100 aggregation) and the benchmark table, where isomer tasks use their own cutoff. DOI [10.1021/acs.jcim.8b00839](https://doi.org/10.1021/acs.jcim.8b00839), arXiv:[1811.09621v2](https://arxiv.org/abs/1811.09621v2).
