# Transition resources

For a real-weighted finite-state HMM with decidable state equality, observations through $x_T$,
predecessor lists given as finite sets containing every nonzero incoming edge, and a nonempty finite
set $P$ of tracked transitions, the transition-only table agrees on each tracked column with the
time-counted transition program. If each state belongs to at most $d$ predecessor sets and
$1 \le d$, the program uses at most $11\,(T + 1)\,|S|\,|P|\,d$ arithmetic operations; the
corresponding compact slice has exactly $(|P| + 1)\,|S|$ cells. Symbol equality is decidable for the
mixed-table interface. Source: Churbanov and Winters-Hilt (2008), Methods, forward sweep, which
states the bounds $O(TNQQ_{\max})$ on time and $O(NQ)$ on memory.
