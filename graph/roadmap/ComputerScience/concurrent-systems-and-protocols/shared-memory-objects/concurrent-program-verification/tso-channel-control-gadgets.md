# Channel-control gadgets for the update-fair TSO construction

Let $(S,M,\delta)$ be a perfect channel system. Use distinct shared variables $x_{\mathrm{wr}},x_{\mathrm{rd}},y$ over a finite data domain containing $M$, a marker $\bot\notin M$, and two distinct flag values $0$ and $1$. Write $\mathsf{wr}(x,d)$ for a TSO write of $d$ to $x$, $\mathsf{rd}(x,d)$ for a TSO read enabled when the process observes $d$ at $x$, and $\mathsf{skip}$ for an instruction that changes only the local control state. The first process has a copy of each state in $S$. For each edge of $\delta$ from $s$ to $t$, join the corresponding copies by a directed path with the following instruction labels in order: $\mathsf{skip}$ for a skip edge; $\mathsf{wr}(x_{\mathrm{wr}},m),\mathsf{wr}(y,1)$ for a send edge $!m$; and $\mathsf{skip},\mathsf{rd}(x_{\mathrm{rd}},m),\mathsf{rd}(x_{\mathrm{rd}},\bot)$ for a receive edge $?m$. The internal states of every path are fresh and distinct, and the process has no other edges.

## Depends on

- [State reachability in a perfect channel system](perfect-channel-state-reachability.md)
- [The x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md)

## Proof depends on

None.

## Sources

- Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024, EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 7, Figure 3, p. 164.
