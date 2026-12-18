# Action-matrix products compute deterministic run endpoints

Use the state vectors $e_s$ and action matrices $B_a$ of a finite total deterministic interaction machine, with $f_a$ denoting the next-state function for action $a$. Fix a starting state $s_0$ and a word $a_1,\ldots,a_k$ of machine actions, with $k\ge 0$. For each $1\le i\le k$, put $s_i=f_{a_i}(s_{i-1})$. Then

$$
e_{s_0}B_{a_1}\cdots B_{a_k}=e_{s_k},
$$

where the product for $k=0$ is the identity matrix.

## Depends on

- [Interactive device state machines](interactive-device-state-machines.md)
- [State-to-state reachability by action matrices](deterministic-interface-reachability.md)

## Proof depends on

None.

## Sources

- Harold Thimbleby, "User Interface Design With Matrix Algebra", ACM Transactions on Computer-Human Interaction 11(2), 181–236 (2004), §2.3, pp. 187–188 (successive transitions by matrix multiplication), and §3.1, pp. 189–190 (zero actions). Archived version: https://web.archive.org/web/20240421093327/https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=f5f87ecf5b9482b065e01f3eb0758ed7dfdd7882
