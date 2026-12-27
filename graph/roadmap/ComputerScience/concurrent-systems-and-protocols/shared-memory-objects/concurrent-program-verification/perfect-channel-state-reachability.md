# State reachability in a perfect channel system

A perfect channel system consists of a finite set $S$ of control states, a finite message alphabet $M$, and a relation $\delta\subseteq S\times(\{!m,?m:m\in M\}\cup\{\mathsf{skip}\})\times S$. A configuration is a pair $(s,w)$ with $s\in S$ and $w\in M^*$, written with the oldest message on the left. For an edge from $s$ to $t$, a send $!m$ replaces $w$ by $wm$, a receive $?m$ replaces $mw$ by $w$ and is disabled unless the channel begins with $m$, and a skip leaves the word unchanged. Each such step changes the control state to $t$, and no other steps are allowed. The state reachability problem asks, given such a system, an initial configuration $(s_0,w_0)$, and a state $s_F\in S$, whether a finite sequence of zero or more steps ends at $(s_F,w_F)$ for some $w_F\in M^*$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024, EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 2, Perfect Channel Systems, p. 156.
