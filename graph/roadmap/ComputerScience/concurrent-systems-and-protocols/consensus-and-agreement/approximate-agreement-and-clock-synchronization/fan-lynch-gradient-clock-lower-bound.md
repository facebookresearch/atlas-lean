# Fan–Lynch Ω(log D / log log D) lower bound for gradient clock synchronization

In gradient clock synchronization on networks of diameter D, with hardware clocks of positive drift, positive delay uncertainty and a minimum logical clock rate, some execution on a path network forces two adjacent nodes to a skew of Ω(log D / log log D) for all large D.

**Theorem (Fan and Lynch, 2006).** Consider clock synchronization algorithms in the source's model: each node has a hardware clock whose rate may vary arbitrarily in $[1 - \rho, 1 + \rho]$ for a fixed $\rho \in (0, 1)$, messages between neighbours have delays that may vary arbitrarily in $[0, d]$ for a fixed $d > 0$ (positive delay uncertainty), and each node computes a logical clock from its hardware clock and the messages it receives, subject only to a minimum progress condition: logical clocks increase at rate at least a fixed constant $\alpha > 0$ (no maximum rate is imposed). Then there are constants $c > 0$ and $D_0$, depending on $\rho$, $d$ and $\alpha$, such that for every algorithm and every $D \ge D_0$ there is an execution of the algorithm on the path network with $D + 1$ nodes (diameter $D$) in which the logical clocks of two adjacent nodes differ by at least $c \log D / \log \log D$. In particular, the *gradient property*, that the skew between two nodes be bounded by a function of their distance alone that stays bounded at distance $1$ as $D$ grows, cannot be achieved. The hypotheses are needed: with $\rho = 0$, $d = 0$ (perfect clocks with a common origin and no delay uncertainty) all nodes can keep identical logical clocks.

The later bound of Lenzen, Locher and Wattenhofer, $\Omega(\log_b D)$ with $b$ depending also on a *maximum* logical clock rate $\beta$, is a different statement: it assumes bounded logical clock rates and gives a stronger bound in that model; the bound here assumes only a minimum rate.

## Expansion

The proof follows the source's adversarial, iterative strategy. Starting from an execution in which the two ends of the path have skew $\Omega(d D)$, which delay uncertainty makes unavoidable, the adversary repeatedly focuses on a shorter path segment with a large average skew per unit distance, and by speeding up hardware clocks on part of the segment, within the drift bound, and adjusting message delays within $[0, d]$ so that the change is invisible to the nodes for a while, it increases the skew per unit distance on a sub-segment; the minimum progress condition prevents nodes from simply waiting. Each step shrinks the segment by a factor depending on the current skew bound, and the number of steps that fit before the segment has length $1$ yields the $\log D / \log \log D$ bound for large $D$.

Key unstated prerequisites needed before this node is ready for formalization:

- Timed executions with hardware clocks of drift $\rho > 0$ and message delays in $[0, d]$, $d > 0$.
- Indistinguishability of executions that differ by consistent changes of clock rates and delays.
- The minimum progress condition on logical clocks.
- The iterative skew-amplification argument on path segments.

## Depends on

- [Timed message-passing runs](../../distributed-execution-models/timed-message-passing-runs.md)

## Proof depends on

- [Lundelius–Lynch skew bound in the lockstep drift-free model](lundelius-lynch-skew-bound-in-the-lockstep-drift-free-model.md)
- [Timed message-passing runs](../../distributed-execution-models/timed-message-passing-runs.md)

## Sources

- Rui Fan and Nancy Lynch, "Gradient clock synchronization", *Distributed Computing* 18(4), 2006, 255–266, [https://doi.org/10.1007/s00446-005-0135-6](https://doi.org/10.1007/s00446-005-0135-6) (main lower bound).
- Fabian Kuhn, Christoph Lenzen, Thomas Locher and Rotem Oshman, "Optimal gradient clock synchronization in dynamic networks", *Proceedings of the 29th ACM Symposium on Principles of Distributed Computing (PODC 2010)*, 2010, 430–439, [https://doi.org/10.1145/1835698.1835799](https://doi.org/10.1145/1835698.1835799) (Sections 1 and 2, describing the Fan–Lynch bound and its minimum-progress hypothesis, read in the extended version [arXiv:1005.2894v3](https://arxiv.org/abs/1005.2894v3)).
