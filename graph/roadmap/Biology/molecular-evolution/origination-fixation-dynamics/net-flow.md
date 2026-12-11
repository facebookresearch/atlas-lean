# Net flow of the regeneration process

For real rates $w$, $u$, $v$ and class
frequencies $x : \mathbb{N} \to \mathbb{R}$, the net flow into class $0$ is
$v \sum_{j \ge 1} x_j - w x_0$, into class $1$ it is $w x_0 - (u + v) x_1$, and into class
$i + 2$ it is $u x_{i+1} - (u + v) x_{i+2}$, with the sum $\sum_{j \ge 1} x_j$ read as $0$ when
the series does not converge absolutely.

## Sources

- introduced here, for the regeneration process of A. H. Knoll and M. A. Nowak, *The timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3 and its legend), with the wild type as class $0$, the starting sequence as class $1$, and a destroyed search returning to class $0$, the reading under which the frequencies stated there form a steady state; it is stated there in words, with $k$ steps to a target class: the starting condition is generated at rate $w$, each step occurs at rate $u$, and inactivating mutations at rate $v$ destroy the search.
