# Rectangular automata

An interval *with rational or infinite endpoints* is a set $I \subseteq \mathbb{R}$ for which there are a lower endpoint
$a \in \mathbb{Q} \cup \{-\infty\}$ and an upper endpoint $b \in \mathbb{Q} \cup \{+\infty\}$ such that $I$ contains every real
$x$ with $a < x < b$ and every $x \in I$ satisfies $a \le x \le b$. Each finite endpoint may or may not belong to $I$, and
$I$ may be empty.

A *rectangular automaton* with a finite set $L$ of locations, a finite set $E$ of named edges and real variables
$x_1, \ldots, x_n$ consists of the following data, where every interval has rational or infinite endpoints.

- For each location $\ell \in L$ and each variable $x_i$, three intervals: the initial values $\mathrm{Init}(\ell)_i$, the
  values $\mathrm{Inv}(\ell)_i$ allowed while the automaton stays at $\ell$ (the invariant), and the rates
  $\mathrm{Flow}(\ell)_i$. The interval of rates is moreover a closed subset of $\mathbb{R}$.
- For each edge $e \in E$, a source location $s(e)$, a target location $t(e)$ and the set
  $U(e) \subseteq \{x_1, \ldots, x_n\}$ of the variables that $e$ resets.
- For each edge $e$ and each variable $x_i$, two intervals: the pre-jump values $\mathrm{Guard}(e)_i$ that enable $e$, and
  the post-jump values $\mathrm{Target}(e)_i$.

The products of these intervals over the variables are the rectangles of the automaton. The case $n = 0$ is allowed, and
distinct edges may have the same source and the same target.

**The hybrid automaton it describes.** The definition consists of the data above only. They describe a
[hybrid automaton](hybrid-automata-and-their-executions.md) on the same locations and edges as follows.

- Its initial regions, invariants and guards are the rectangles $\prod_i \mathrm{Init}(\ell)_i$, $\prod_i \mathrm{Inv}(\ell)_i$
  and $\prod_i \mathrm{Guard}(e)_i$.
- Its flow condition at $\ell$ is the rectangular differential inclusion $\dot x \in \prod_i [a_i, b_i]$, where
  $[a_i, b_i] = \mathrm{Flow}(\ell)_i$ with $a_i$ rational or $-\infty$ and $b_i$ rational or $+\infty$. An infinite endpoint is
  not itself a rate, and $[a_i, b_i]$ is empty when $a_i > b_i$.
- Its reset relation along $e$ relates a pre-jump point $x$ to the points $y$ of the target rectangle
  $\prod_i \mathrm{Target}(e)_i$ with $y_i = x_i$ for every variable $x_i \notin U(e)$. So $y_i \in \mathrm{Target}(e)_i$ is required
  in every coordinate, reset or not, and a variable that is not reset must in addition keep its pre-jump value.

A jump along $e$ from $(s(e), x)$ to $(t(e), y)$ is legal if $x$ satisfies the guard of $e$, the reset relation relates $x$ to $y$,
and $y$ lies in the invariant $\prod_i \mathrm{Inv}(t(e))_i$ of the target location. The invariant of the source location is not
required of $x$. A point that satisfies the guard therefore need not have a legal jump along $e$.

## Remarks

The source's claims beyond the statement above. In the source (Sec. 2) the intervals of rates may be open, half-open or
closed, and a rectangular automaton also carries observation labels.

## Sources

- T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid Automata?*, UC Berkeley Memorandum UCB/ERL M98/22 (preliminary version STOC 1995), Sec. 2 (rectangular regions, rectangular automata). <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf>
