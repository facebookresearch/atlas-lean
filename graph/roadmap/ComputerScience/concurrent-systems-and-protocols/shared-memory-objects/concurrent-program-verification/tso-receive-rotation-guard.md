# The guarded first process in the process-fair TSO construction

Let $(S,M,\delta)$ be a perfect channel system with a designated final state $s_F\in S$. Use four distinct shared variables $x_{\mathrm{wr}},x_{\mathrm{rd}},y,z$ over a finite data domain containing $M$, a marker $\bot\notin M$, distinct flag values $0$ and $1$, and a distinct code $d_e$ for each $e\in\delta$, with no code equal to $\bot$. Write $\mathsf{rd}(x,d)$ for a TSO read enabled when the executing process observes $d$ at $x$ and $\mathsf{wr}(x,d)$ for a TSO write of $d$ to $x$. In the surrounding program, $z$ initially holds $\bot$, and for each $e\in\delta$ a separate auxiliary process has one local state and only the self-loop $\mathsf{wr}(z,d_e)$.

The first process has a copy of each state in $S$. For each edge $e$ from $s$ to $t$, join their copies by a directed path whose instruction labels, in order, are $\mathsf{rd}(z,d_e)$ for a skip edge; $\mathsf{rd}(z,d_e),\mathsf{wr}(x_{\mathrm{wr}},m),\mathsf{wr}(y,1)$ for a send edge $!m$; and $\mathsf{rd}(z,d_e),\mathsf{rd}(x_{\mathrm{rd}},m),\mathsf{rd}(x_{\mathrm{rd}},\bot)$ for a receive edge $?m$. All internal states are fresh and distinct, including across paths. Let $Q$ consist of the control-state copies and these internal states, and for each $m\in M$ let $H_m\subseteq Q$ consist of both internal states of every path for a receive edge $?m$.

Add a fresh state $q_{\mathrm{safe}}\notin Q$ and, for each $m\in M$ and $q\in Q\setminus H_m$, add the edge $q\xrightarrow{\mathsf{rd}(x_{\mathrm{rd}},m)}q_{\mathrm{safe}}$. There are no other edges, so $q_{\mathrm{safe}}$ has no outgoing edges. The avoided set of first-process states is the singleton containing the copy of $s_F$: a visit to that copy violates the safety objective, whereas a visit to $q_{\mathrm{safe}}$ does not.

## Depends on

- [State reachability in a perfect channel system](perfect-channel-state-reachability.md)
- [The x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md)

## Proof depends on

None.

## Sources

- Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024, EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 8, Figure 5, transition-selection construction and unmatched-rotation guard, pp. 165–167.
