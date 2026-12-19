# The initial configuration of the Post correspondence choreography

For a binary Post correspondence instance with tiles $(s_i,t_i)$ indexed by $1\leq i\leq n$, take participants $A_1,\ldots,A_n,A,B$ and shared service names $a,b$. Its initial configuration is the pair $(\sigma,C)$ with choreography

$$
C=\mathrm{Random}(A_1,\ldots,A_n,B,a)\mid\mathrm{Append}(A,B,b).
$$

The first component writes indices to $r$ at $B$; the second is the appending term for the given tiles. The initial store $\sigma$ assigns the empty word $\varepsilon$ to $\mathit{str}_1,\mathit{str}_2$ at $A$ and to $\mathit{tmp}_1,\mathit{tmp}_2$ at $B$. It assigns the index $1$ to $r$ at $B$.

## Depends on

- [A domino is a pair of words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [The global calculus of choreographies](../global-calculus.md)
- [The index-writing choreography](index-writer.md)
- [The word-appending choreography](word-appender.md)

## Proof depends on

None.

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt and Hugo A. López, [“A Logic for Choreographies”](https://doi.org/10.4204/EPTCS.69.3), *EPTCS* 69 (2011), Definition 4.2, p. 38, the displayed initial configuration. [Open text](https://arxiv.org/pdf/1110.4159v1#page=10).
