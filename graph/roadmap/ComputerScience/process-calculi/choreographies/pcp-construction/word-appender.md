# The word-appending choreography

Fix an indexed family of pairs $(s_i,t_i)$ of binary words, $1\leq i\leq n$, participants $A,B$, and a shared service name $b$. In the term $\mathrm{Append}(A,B,b)$, $A$ holds the variables $\mathit{str}_1,\mathit{str}_2$ and $B$ holds $\mathit{tmp}_1,\mathit{tmp}_2,r$. The term is the following recursion, where the dots between actions denote sequencing:

$$
\mu X.\; A\to B:b(k).\; A\to B:k\langle\mathit{str}_1,\mathit{tmp}_1\rangle.\; A\to B:k\langle\mathit{str}_2,\mathit{tmp}_2\rangle.\; D .
$$

Here $D$ tests $r$ at $B$ against $1,\ldots,n$ in that order by nested conditionals. Its branch for $r=i$ is

$$
B\to A:k\langle\mathit{tmp}_1\cdot s_i,\mathit{str}_1\rangle.\; B\to A:k\langle\mathit{tmp}_2\cdot t_i,\mathit{str}_2\rangle.\; X ,
$$

where $\cdot$ denotes word concatenation. If no test succeeds, the continuation is $X$. Both return messages in a selected branch use its index $i$; the top word is sent first and the bottom word second.

## Depends on

- [The global calculus of choreographies](../global-calculus.md)
- [A domino is a pair of words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)

## Proof depends on

None.

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt and Hugo A. López, [“A Logic for Choreographies”](https://doi.org/10.4204/EPTCS.69.3), *EPTCS* 69 (2011), Definition 4.2, pp. 37–38, the term $\mathrm{Append}$. [Open text](https://arxiv.org/pdf/1110.4159v1#page=10).
