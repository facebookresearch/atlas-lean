# Timed automata as rectangular automata

A [rectangular automaton](rectangular-automata.md) is a *timed automaton* if all of the following hold.

- Every variable has rate exactly $1$ at every location: $\mathrm{Flow}(\ell)_i = \{1\}$ for every location $\ell$ and every
  variable $x_i$.
- For every location $\ell$, the initial region $\prod_i \mathrm{Init}(\ell)_i$ is empty or a single point.
- For every edge $e$ and every variable $x_i$ that $e$ resets, there is a rational number $q$ with
  $\mathrm{Target}(e)_i = \{q\}$. So, for a fixed pre-jump valuation and a fixed edge, at most one post-jump valuation is
  allowed.

Several edges may be enabled at the same state, and an edge need not have a successor. The value $q$ may depend on $e$ and
$x_i$ and need not be $0$, its value in the classical formulation. The invariants, the guards and the target intervals of the
variables that an edge does not reset are not restricted further.

## Sources

- T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid Automata?*, UC Berkeley Memorandum UCB/ERL M98/22 (preliminary version STOC 1995), Sec. 3.1 (deterministic jumps, timed automata). <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf>
