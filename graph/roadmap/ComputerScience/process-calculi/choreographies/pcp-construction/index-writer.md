# The index-writing choreography

Let $A_1,\ldots,A_n$ be the participants that write indices, $B$ the participant with the store variable $r$, and $a$ a shared service name. The choreography $\mathrm{Random}(A_1,\ldots,A_n,B,a)$ is the parallel composition, for $1\leq i\leq n$, of the terms

$$
\mu X.\; A_i\to B:a(k).\; A_i\to B:k\langle i,r\rangle.\; X .
$$

Each component opens its own session with $B$ on $a$, sends the constant $i$ into $r$ at $B$ over the fresh session channel $k$, and repeats. The choice of which component writes next is by interleaving, not by a probability distribution.

## Depends on

- [The global calculus of choreographies](../global-calculus.md)

## Proof depends on

None.

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt and Hugo A. López, [“A Logic for Choreographies”](https://doi.org/10.4204/EPTCS.69.3), *EPTCS* 69 (2011), Table 1 (p. 32) and Definition 4.2 (pp. 37–38), the term $\mathrm{Random}$. [Open text](https://arxiv.org/pdf/1110.4159v1#page=10).
