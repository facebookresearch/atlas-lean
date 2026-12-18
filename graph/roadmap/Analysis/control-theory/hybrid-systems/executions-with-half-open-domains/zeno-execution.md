# Zeno execution

Consider a hybrid-automaton execution starting at time $a_0=0$. In the half-open invariant convention, each segment $i$ followed by another segment has time interval $[a_i,b_i]$, with $a_i\le b_i$ and $b_i=a_{i+1}$. The mode invariant is required on $[a_i,b_i)$, and the jump from segment $i$ to segment $i+1$ occurs at time $b_i$. The execution is Zeno if it has a segment for every $i=0,1,2,\ldots$ and $\sup_{i\ge 0} b_i<\infty$. Jumps at the same time count separately.

## Depends on

- [Executions of a hybrid automaton](executions-of-a-hybrid-automaton.md)

## Proof depends on

None.

## Sources

- J. Zhang, K. H. Johansson, J. Lygeros and S. Sastry, "Zeno hybrid systems", International Journal of Robust and Nonlinear Control 11 (2001), doi:10.1002/rnc.592, §2.1, Definitions 2–3 and the paragraph following Definition 3, pp. 437–438.
