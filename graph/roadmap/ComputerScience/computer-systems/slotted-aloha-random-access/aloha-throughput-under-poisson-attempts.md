# Aloha throughput under Poisson attempts

If transmission attempts are Poisson, a slot succeeds with probability $Ge^{-G}$, at most $1/e$, attained at one attempt per slot; for unslotted Aloha the vulnerable period doubles and the throughput is $Ge^{-2G}$, at most $1/(2e)$.

**Theorem.**

1. *(Slotted.)* Suppose the number $Y$ of transmission attempts in a slot is Poisson with mean $G \ge 0$, and a slot succeeds iff $Y = 1$ (collision or perfect reception). Then the slot is idle with probability $e^{-G}$, successful with probability $G e^{-G}$, and a collision with probability $1 - e^{-G} - G e^{-G}$. The success probability $G e^{-G}$ is strictly increasing on $[0,1]$ and strictly decreasing on $[1, \infty)$, with maximum $1/e \approx 0.368$ at $G = 1$; at $G = 1$ the collision probability is $1 - 2/e \approx 0.264$.
2. *(Unslotted, or pure, Aloha.)* Suppose unit-length packets start transmission at the points of a Poisson process of rate $G$ per unit time, and an attempt succeeds iff no other attempt starts within one time unit before or after it. Then each attempt succeeds with probability $e^{-2G}$, the throughput (expected successful transmissions per unit time) is $G e^{-2G}$, and its maximum is $1/(2e) \approx 0.184$, attained at $G = 1/2$.

*Example.* At $G = 1/2$, a slotted channel succeeds with probability $\tfrac12 e^{-1/2} \approx 0.303$, while an unslotted channel delivers $\tfrac12 e^{-1} \approx 0.184$ packets per unit time.

*Boundaries.* Each clause is exact under its Poisson-attempt hypothesis, but in slotted Aloha the attempts are not exactly Poisson: under the infinite-node assumption new arrivals are Poisson, while retransmissions depend on the backlog, so $G e^{-G}$ is the approximation $P_{\mathrm{succ}}(n) \approx G(n)e^{-G(n)}$ with a state-dependent $G(n)$. Likewise the pure-Aloha formula assumes the backlog is the same in the intervals around an attempt. The equation $\lambda = G e^{-G}$ suggests two equilibria for every $\lambda < 1/e$, but it ignores the dynamics: ordinary slotted Aloha is unstable under the infinite-node assumption for every $\lambda > 0$. The value $1/e$ is not an upper bound for all multiaccess algorithms; strategies that use a node's own retransmission history (splitting or tree algorithms) achieve higher maximum stable throughput.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Poisson law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on


- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Poisson law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Slot outcome probabilities under Poisson attempts](poisson-slotted-outcome-probabilities.md)
- [Collision window for unit-length packets](unit-packet-collision-window.md)
- [Pure Aloha success probability from adjacent gaps](pure-aloha-success-from-two-gaps.md)

## Expansion

Slotted: The slot outcome law gives the Poisson masses at zero and one and the collision probability as their complement. To establish strict monotonicity and the unique maximum $1/e$ at $G=1$, compute $(Ge^{-G})'=(1-G)e^{-G}$ and use its sign on either side of $1$.

Unslotted: The unit-packet collision window and the two-gap lemma give the success probability $e^{-2G}$ once the adjacent gap laws are known. For a homogeneous Poisson process of rate $G>0$, justify that the gaps immediately before and after a typical attempt, as seen from that attempt rather than from a fixed observation time, are independent exponentials of rate $G$. To obtain exact throughput $Ge^{-2G}$, justify why the expected number of successful starts in any half-open interval of length one equals the attempt intensity times the typical-attempt success probability. At $G=0$ there are no attempts, so throughput is zero and no typical-attempt success probability is needed. Finally, compute $(Ge^{-2G})'=(1-2G)e^{-2G}$ and use its sign on either side of $G=1/2$ to establish the unique maximum $1/(2e)$.

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Chapter 4 ("Multiaccess Communication"); chapter text published by the first author: <https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf>. Section 4.2.2 (pp. 277–278, Fig. 4.2): with Poisson attempts of mean $G$ the success probability is $Ge^{-G}$, maximal $1/e$ at $G = 1$, and the two-equilibria caveat; Section 4.2.3 (pp. 282–283): idle, success and collision probabilities $1/e$, $1/e$, $1 - 2/e$ at $G = 1$, ordinary slotted Aloha unstable for every positive arrival rate, higher throughputs in Section 4.3; Section 4.2.4 (pp. 287–288): Eqs. (4.13)–(4.14), pure Aloha throughput $G(n)e^{-2G(n)}$ with maximum $1/(2e)$ at $G = 1/2$ and the equal-backlog approximation. The source gives the maxima only; the monotonicity on $[0, 1]$ and $[1, \infty)$ (and on $[0, 1/2]$ and $[1/2, \infty)$ for pure Aloha) follows from the derivatives computed in the Expansion.
