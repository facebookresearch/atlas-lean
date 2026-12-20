# Two-piece linear integer loops

A two-piece linear integer loop has a common guard and tests the sign of one coordinate to choose its update. Its data are positive integers $n,p$, an index $1\le i\le n$, a matrix $B\in\mathbb Z^{p\times n}$, a vector $b\in\mathbb Z^p$ and two matrices $A_0,A_1\in\mathbb Z^{n\times n}$.

At a state $x\in\mathbb Z^n$ the loop stops if any component of $Bx$ is less than the corresponding component of $b$. Otherwise its next state is

$$
x' = \begin{cases}
A_0x & x_i\le 0,\\
A_1x & x_i>0.
\end{cases}
$$

The two paths form a deterministic integer linear-constraint loop. Both require $Bx\ge b$. One path adds $x_i\le 0$ and the other adds $x_i\ge 1$. Neither update has a translation term. The update matrices may coincide, and the guard need not admit any state.

An infinite execution is a sequence $x^{(0)},x^{(1)},\ldots$ in $\mathbb Z^n$ such that for each nonnegative integer $t$ the guard holds at $x^{(t)}$ and the displayed update takes it to $x^{(t+1)}$.

**Encoding convention for the decision problems.** List $n,p,i,B,b,A_0,A_1$ in that order, with matrices in row order and vectors in coordinate order. Encode each integer by a sign bit ($1$ for negative, $0$ otherwise), then $k$ ones and a zero, then the $k$ binary digits of its magnitude, most significant first, without leading zeros except for the single digit $0$. Prefix the concatenation by a single $1$ and read it as a binary natural number. Reject malformed codes. This encoding is a convention here, not part of the survey.

## Depends on

- [Linear-constraint loops](../linear-constraint-loops.md)
- [Integer step by guard and update](../../integer-step-iff.md)

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine and James Worrell, *Termination Analysis of Linear-Constraint Programs*, [arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3) (2026), §3.3, Theorem 3.8, p. 38 (loop data and update); §2.3, pp. 12–14, especially Remark 2.1, and §2.3.2.1, p. 16 (executions, integer inequalities and paths).
