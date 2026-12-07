# Delayed widening iteration

Delaying widening for a fixed finite number of un-widened Kleene steps preserves finite ascending stabilization at a sound post-fixpoint while recovering the exact least fixed point for loops that stabilize within the delay window.

Let $(L, \le)$ be a pointed $\omega$-complete partial order with bottom $\bot$, let $F : L \to L$ be monotone and $\omega$-Scott-continuous (preserving suprema of increasing $\omega$-chains), let $\nabla$ be a [widening operator](../../static-analysis/widening-and-narrowing/operators.md) on $L$, and let $k \in \mathbb{N}$ be a fixed delay threshold. Define the delayed widening sequence $(u_n)_{n \in \mathbb{N}}$ by $u_0 = \bot$ and

$$
u_{n+1} = \begin{cases}
u_n & \text{if } F(u_n) \le u_n, \\
F(u_n) & \text{if } n < k \text{ and } F(u_n) \not\le u_n, \\
u_n \mathbin{\nabla} F(u_n) & \text{if } n \ge k \text{ and } F(u_n) \not\le u_n.
\end{cases}
$$

Then:

1. **Monotonicity.** $u_0 \le u_1 \le u_2 \le \cdots$ is an increasing chain in $L$, with $u_n = F^n(\bot)$ for every $n \le k$ whenever $F(u_j) \not\le u_j$ for all $j < n$.
2. **Finite stabilization and soundness.** There exists $N \in \mathbb{N}$ such that $u_n = u_N$ for all $n \ge N$, and the limit $a = u_N$ satisfies $F(a) \le a$ and $\operatorname{lfp}(F) \le a$, where $\operatorname{lfp}(F)$ is the [least fixed point](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md) of $F$.
3. **Exactness within the delay bound.** If $F^{m+1}(\bot) \le F^m(\bot)$ for some $m \le k$, then $u_m = \operatorname{lfp}(F)$ and the sequence stabilizes at $\operatorname{lfp}(F)$ without invoking $\nabla$.

## Depends on

- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)
- [Least fixed point of a Scott-continuous map](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)
- [Guarded widening iteration reaches a sound bound](../../static-analysis/widening-and-narrowing/upward.md)
- [Kleene's supremum for dcpos is the least fixed point of the ω-chain construction](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/i-sup-iterate-bot-eq-lfp.md)

## Sources

- P. Cousot and R. Cousot, "Comparing the Galois connection and widening/narrowing approaches to abstract interpretation", *PLILP 1992*, LNCS 631, Springer, 1992, pp. 269–295, Section 4, <https://doi.org/10.1007/3-540-55844-6_142>
- B. Blanchet, P. Cousot, R. Cousot, J. Feret, L. Mauborgne, A. Miné, D. Monniaux, and X. Rival, "A static analyzer for large safety-critical software", *PLDI 2003*, pp. 196–207, Section 7.1.2, <https://doi.org/10.1145/781131.781153>
