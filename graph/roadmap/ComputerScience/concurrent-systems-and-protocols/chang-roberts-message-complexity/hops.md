# Hops of a Chang–Roberts message

Let $\mathrm{id}$ assign a natural-number identifier to
each process $0, \dots, n$ of the Chang–Roberts ring. The hops of process $j$ are the least
distance forward from $j$ to a process $k$ with $\mathrm{id}(j) \le \mathrm{id}(k)$, where the
distance from $j$ to itself is $n + 1$, the whole ring.

## Sources

- introduced here, for the number of passes of message $i$ in E. Chang and R. Roberts, "An improved algorithm for decentralized extrema-finding in circular configurations of processes", Communications of the ACM 22(5) (1979), 281–283, Performance Analysis, which counts them there for the distinct numbers $1, \dots, n$ on a circle.
