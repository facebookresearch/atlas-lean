# Augmenting paths need not reach a maximum flow on irrational capacities

There are finite directed networks with irrational arc capacities on which the Ford–Fulkerson method, for a suitable choice of augmenting paths, never terminates, and the values of its flows converge to a limit strictly smaller than the maximum flow value. Examples are Ford and Fulkerson's 10-vertex network and Zwick's networks with 6 vertices and 9 edges, one of whose capacities is $(\sqrt{5} - 1)/2$.

## Proof idea

With $\phi = (\sqrt{5} - 1)/2$, the identity $\phi^{k} = \phi^{k-2} - \phi^{k-1}$ lets a cyclic choice of augmenting paths push the geometrically decreasing amounts $\phi^k$, so the flow values converge to a finite limit below the capacity of a minimum cut.

## Depends on

- [Max-flow min-cut theorem](../max-flow-min-cut-theorem/max-flow-min-cut.md)

## Proof depends on

None.

## Sources

- L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8, <https://doi.org/10.1515/9781400875184>
- U. Zwick, "The smallest networks on which the Ford–Fulkerson maximum flow procedure may fail to terminate", *Theoretical Computer Science* 148(1) (1995), 165–170, <https://doi.org/10.1016/0304-3975(95)00022-O>
