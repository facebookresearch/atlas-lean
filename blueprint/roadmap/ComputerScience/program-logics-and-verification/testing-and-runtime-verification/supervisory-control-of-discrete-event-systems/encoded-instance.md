# Encoded instance of the observation-consistency problem

A pushdown automaton whose states,
stack symbols and input letters are natural numbers, given by a list of transitions
$((q, a, \gamma), (q', u))$, meaning that in state $q$, reading the input option $a$ (a letter, or
none for an $\varepsilon$-move) with top stack symbol $\gamma$, it may move to state $q'$ and
replace $\gamma$ by the list $u$; together with a start state, an initial stack symbol, a list
of accepting states, and lists of letters forming the alphabet $\Sigma$, the high-level events
$\Sigma_{hi}$ and the observable events $\Sigma_o$.
