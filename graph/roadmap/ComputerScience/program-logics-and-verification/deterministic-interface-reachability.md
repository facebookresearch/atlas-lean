# State-to-state reachability by action matrices

Let a deterministic interaction machine have states $S=\{1,\ldots,N\}$ with $N\ge 1$ and a finite action set $A$. Suppose every action $a\in A$ acts by a total function $f_a:S\to S$. Write $B_a$ for the $N\times N$ matrix whose $(i,j)$ entry is $1$ if $f_a(i)=j$ and $0$ otherwise, and let $e_i$ be the row vector with a single $1$ at position $i$ and zeros elsewhere. A state $t\in S$ is reachable from $s\in S$ if there are an integer $k\ge 0$ and actions $a_1,\ldots,a_k\in A$ such that

$$
e_s B_{a_1}\cdots B_{a_k}=e_t.
$$

The matrices are multiplied in the order the actions are performed. For $k=0$ the product is the identity matrix, so the empty sequence reaches $s$ itself.

## Depends on

- [Interactive device state machines](interactive-device-state-machines.md)

## Proof depends on

None.

## Sources

- Harold Thimbleby, "User Interface Design With Matrix Algebra", ACM Transactions on Computer-Human Interaction 11(2), 181–236 (2004), §2.3, pp. 187–188, and §3.1, pp. 189–190 (zero actions). Archived version: https://web.archive.org/web/20240421093327/https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=f5f87ecf5b9482b065e01f3eb0758ed7dfdd7882
