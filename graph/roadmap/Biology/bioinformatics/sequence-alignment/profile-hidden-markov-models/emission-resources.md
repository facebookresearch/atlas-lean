# Emission resources

For a real-weighted finite-state HMM with decidable state and symbol equality, observations
through $x_T$, predecessor sets containing every nonzero incoming edge, and a nonempty finite set
$P$ of tracked state-symbol pairs, the emission-only table agrees on each tracked column with the
time-counted emission program. If each state belongs to at most $d$ predecessor sets and $1 \le d$,
the program uses at most $12\,(T + 1)\,|S|\,|P|\,d$ arithmetic operations; the corresponding compact
slice has exactly $(|P| + 1)\,|S|$ cells. Taking all $D$ symbols in each of $E$ emitting states
gives $|P| = ED$. Source: Churbanov and Winters-Hilt (2008), Methods, forward sweep, which states
the bounds $O(TNEDQ_{\max})$ on time and $O(NED)$ on memory for discrete emissions.
