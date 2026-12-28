# Symmetric unidirectional ring protocols

A symmetric unidirectional ring protocol has one process template. Fix a positive integer $M$, a set of values $D=\{0,\ldots,M-1\}$ and an action table $A\subseteq D^3$. Neither $M$ nor $A$ depends on the size of the ring.

For each finite $N>1$, a state is a vector $x\in D^N$. Process $i$ reads the pair $(x_{i-1},x_i)$, with indices modulo $N$. For $N=2$ each process reads its own value and the other process's value. Rings of size one are excluded.

An action $(a,b,c)\in A$ is enabled at $i$ exactly when the pair is $(a,b)$. One step chooses one enabled action at one process and replaces $x_i$ by $c$, leaving every other entry unchanged. A state with no enabled action is a deadlock.

The template is **deterministic** if each pair $(a,b)$ has at most one output $c$. It is **self-disabling** if, whenever $(a,b,c)\in A$, there is no $d\in D$ with $(a,c,d)\in A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=95), FMCAD 2019, pp. 78–86, §I, p. 78 (read and write sets), §II, pp. 79–80 (interleaving, Definitions II.1–II.2, the restrictions beside Figure 1 and the definition of deadlock).
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), §2, pp. 3–4, gives the same process model.
