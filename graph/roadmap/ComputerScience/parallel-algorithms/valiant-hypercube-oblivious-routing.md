# Valiant's theorem: O(log N) randomized oblivious permutation routing on the hypercube

In sharp contrast to deterministic oblivious routing (which suffers $\Omega(\sqrt{N} / d^{3/2})$ worst-case delay), two-phase randomized routing delivers any permutation on the $N$-node Boolean hypercube in $O(\log N)$ steps with high probability.

**Theorem (Valiant, 1982; Valiant and Brebner, 1981).** Consider the $d$-dimensional Boolean hypercube $Q_d$ on $N = 2^d$ vertices, where each vertex initially holds one packet destined for a distinct target vertex under an arbitrary permutation $\pi : \{0, 1\}^d \to \{0, 1\}^d$. Under Valiant's two-phase oblivious routing protocol—in Phase 1 each packet picks an independent uniformly random intermediate vertex $r_v \in \{0, 1\}^d$ and routes along bit-fixing edges to $r_v$, and in Phase 2 routes along bit-fixing edges from $r_v$ to $\pi(v)$—every packet reaches its destination within

$$
O(\log N) = O(d)
$$

synchronous steps with probability at least $1 - N^{-c}$ (for any desired constant $c > 0$, choosing the hidden constant in $O(d)$ accordingly).

## Depends on

- [Hypercube graph](../../GraphTheory/extremal-graph-theory/tur-n-problems-in-the-hypercube/hypercube-graph.md)

## Proof depends on

- [Hypercube graph](../../GraphTheory/extremal-graph-theory/tur-n-problems-in-the-hypercube/hypercube-graph.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize the $d$-dimensional hypercube $Q_d$, bit-fixing (canonical dimension-order) paths, and FIFO / arbitrary queuing schedules on synchronous edges. Prove the delay-sequence / lag lemma for bit-fixing routes: the delay experienced by any packet $P$ in Phase 1 is bounded by the number of other packets whose Phase 1 paths share at least one edge with $P$ (since bit-fixing paths never rejoin once they diverge). Show that the expected number of Phase 1 packets intersecting a fixed path $P$ is at most $d / 2$, apply Chernoff bounds to the independent indicator variables of other packets to prove delay $\le 6d$ with probability $1 - 2^{-\Omega(d)}$, and take a union bound over all $N = 2^d$ packets; observe by symmetry (time reversal) that Phase 2 has the identical distribution as Phase 1.

## Sources

- L. G. Valiant, "A scheme for fast parallel communication", *SIAM Journal on Computing* 11(2) (1982), 350–361.
- L. G. Valiant and G. J. Brebner, "Universal schemes for parallel communication", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC 1981)*, 263–277.
