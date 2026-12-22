# Register programs with conditional decrement

A program has $m \ge 1$ registers holding natural numbers, $n \ge 1$ instructions numbered from $1$ to $n$, and a final halt instruction at $n+1$. Execution starts at instruction $1$ with a specified vector in $\mathbb N^m$, which may be all zeros.

Each instruction at a position $k \le n$ selects a register $i \in \{1,\ldots,m\}$ and acts as follows, leaving the other registers unchanged:

- **Increment:** add one to register $i$ and continue at $k+1$.
- **Conditional decrement** with target $j \in \{1,\ldots,n+1\}$: if register $i$ is zero, change nothing and continue at $k+1$. Otherwise subtract one from it and continue at $j$.

The run halts when it reaches position $n+1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, p. 758, Definition 1 (program and execution), and Definition 2 (positive register count).
