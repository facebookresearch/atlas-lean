# The normal message-rotation path in the TSO channel simulation

Use the message alphabet $M$, shared variables $x_{\mathrm{wr}},x_{\mathrm{rd}},y$, and data values $\bot,0,1$ of the channel-control gadgets. The helper process’s normal rotation graph has a distinct idle state, one intermediate state for each $m\in M$, and nine further states shared by all message branches. For each $m$, the path from idle through the intermediate state for $m$ to the first shared state has labels $\mathsf{rd}(x_{\mathrm{wr}},m)$ and $\mathsf{wr}(x_{\mathrm{rd}},m)$, in that order. From the first shared state, the path visits the remaining eight shared states in order and then returns to idle. Its nine labels are $\mathsf{wr}(x_{\mathrm{wr}},\bot)$, $\mathsf{mf}$, $\mathsf{rd}(y,0)$, $\mathsf{rd}(y,1)$, $\mathsf{wr}(y,0)$, $\mathsf{mf}$, $\mathsf{rd}(x_{\mathrm{wr}},\bot)$, $\mathsf{wr}(x_{\mathrm{rd}},\bot)$, and $\mathsf{mf}$. Here $\mathsf{mf}$ is a memory fence: it changes only the helper’s local state and is enabled exactly when its own store buffer is empty. This graph specifies the normal transitions, not the separate violation transitions.

## Depends on

- [Channel-control gadgets for the update-fair TSO construction](tso-channel-control-gadgets.md)
- [The x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md)

## Proof depends on

None.

## Sources

- Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024, EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 7, Figure 4, p. 164; Section 8, p. 165, reusing the helper.
