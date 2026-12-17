# Sweep

For a real-weighted HMM on states $S$ and symbols $O$ with decidable equality, observations $x$,
finite predecessor sets $\mathrm{pred}(m)$, and a labeling of columns $K$ by transitions $(i, j)$ or
emissions $(i, \gamma)$, this is the table after $x_0, \dots, x_t$. At the first symbol the forward
column is $\pi(m)\, b(m, x_0)$, transition columns vanish, and matching emission columns receive the
forward weight. At each subsequent symbol every column propagates through $\mathrm{pred}$; a
transition column also receives the preceding forward weight times the new edge and emission weights
if $m = j$, and an emission column receives the new forward weight if both state and symbol match.
No support or normalization condition is imposed in the definition. Source: Churbanov and
Winters-Hilt (2008), Eqs. (3)–(6).
