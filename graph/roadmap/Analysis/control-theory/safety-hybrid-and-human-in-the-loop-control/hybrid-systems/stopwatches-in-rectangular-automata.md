# Stopwatches in rectangular automata

A variable $x_i$ of a [rectangular automaton](rectangular-automata.md) is a *stopwatch* if its rate is fixed at each location
to $0$ or to $1$: for every location $\ell$, $\mathrm{Flow}(\ell)_i = \{0\}$ or $\mathrm{Flow}(\ell)_i = \{1\}$. This is not the
condition $\mathrm{Flow}(\ell)_i = [0, 1]$, which allows rates that vary in time.

## Sources

- T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid Automata?*, UC Berkeley Memorandum UCB/ERL M98/22 (preliminary version STOC 1995), Sec. 3.1 (stopwatches). <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf>
