# Initialized rectangular automata

A [rectangular automaton](rectangular-automata.md) is *initialized* if every edge $e$ resets each variable whose interval of
rates changes along $e$: for every variable $x_i$, if $\mathrm{Flow}(s(e))_i \ne \mathrm{Flow}(t(e))_i$, then $x_i \in U(e)$. Here
$s(e)$ and $t(e)$ are the source and target locations of $e$, $U(e)$ is the set of variables that $e$ resets, and the
intervals of rates are compared as sets of real numbers.

## Sources

- T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid Automata?*, UC Berkeley Memorandum UCB/ERL M98/22 (preliminary version STOC 1995), Sec. 2 (initialization). <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf>
