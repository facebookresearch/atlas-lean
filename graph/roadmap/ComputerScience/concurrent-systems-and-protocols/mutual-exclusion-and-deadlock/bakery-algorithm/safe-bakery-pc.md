# Program counter of a bakery process over safe registers

For process $i$, `raise`,
`writeTicket n`, `lower` and `release`: writing $\mathit{choosing}[i]\gets 1$,
$\mathit{number}[i]\gets n$, $\mathit{choosing}[i]\gets 0$ and $\mathit{number}[i]\gets 0$;
`doorway U m`: choosing, with the entries $U$ still to read and running maximum $m$;
`readNumber U m r c w`, `readChoosing j c w` and `readL3 j c w`: reading $\mathit{number}[r]$ in the
doorway, $\mathit{choosing}[j]$ at L2 and $\mathit{number}[j]$ at L3, the read having started after
$c$ writes of the register had begun, with a write in progress at that instant if $w$ is true;
`afterTicket`: between the ticket and resetting $\mathit{choosing}[i]$; `l2 j`, `l3 j`: at L2 and L3
for index `j`; `crashed`: failed, with the reset of its registers in progress.

## Sources

- introduced here, for the program of processor $i$ of L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which is stated there for reads that may return any value when they overlap a write, and for failures.
