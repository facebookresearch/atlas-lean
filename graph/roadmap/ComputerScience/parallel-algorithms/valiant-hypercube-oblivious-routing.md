# Valiant's theorem: two-phase randomized oblivious O(log N) permutation routing on the hypercube

While every deterministic oblivious permutation-routing algorithm on the $d$-dimensional hypercube ($N = 2^d$ nodes) requires $\Omega(\sqrt{N} / d^{3/2})$ steps in the worst case (Borodin and Hopcroft, 1985), Valiant's two-phase randomized oblivious routing delivers every permutation in $O(\log N)$ steps with overwhelming probability.

**Theorem (Valiant, 1982; Valiant and Brebner, 1981).** Consider synchronous store-and-forward permutation routing on the $d$-dimensional hypercube $Q_d$ ($N = 2^d$ nodes), where each node $v \in \{0, 1\}^d$ holds one packet destined for $\pi(v)$ for an arbitrary worst-case permutation $\pi \in S_N$, at most one packet traverses each directed edge per synchronous time step, and packets waiting at an edge are served under FIFO queueing. Under Valiant's two-phase oblivious routing algorithm:

- **Phase 1:** each packet picks an independent uniformly random intermediate node $r(v) \in \{0, 1\}^d$ and routes along the canonical bit-fixing path $v \to r(v)$;
- **Phase 2:** once Phase 1 completes (or upon reaching $r(v)$ in the pipelined variant), each packet routes along the canonical bit-fixing path $r(v) \to \pi(v)$.

Then for every constant $c > 0$, there exists $K = K(c)$ such that for every permutation $\pi$, all $N$ packets reach their destinations within $K d = O(\log N)$ steps with probability at least $1 - N^{-c}$.

## Depends on

- [Hypercube graph](../../GraphTheory/extremal-graph-theory/tur-n-problems-in-the-hypercube/hypercube-graph.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize bit-fixing paths on the $d$-dimensional hypercube $Q_d$ and prove the delay-sequence / lag lemma for FIFO queueing along non-reconverging (tree-like) paths: the delay experienced by a fixed packet $p$ along its length-$\le d$ path $P$ is at most the number of other packets whose paths share at least one directed edge with $P$. Prove: (1) in Phase 1, the expected number of packets traversing any directed edge is at most $1/2$, so the expected total number of packets intersecting $P$ is at most $d/2$; (2) since intermediate targets $r(u)$ are mutually independent, apply multiplicative Chernoff bounds to show $\Pr[\text{Phase 1 delay of } p > \alpha d] \le 2^{-\Omega(\alpha d)}$; (3) apply a union bound over all $N = 2^d$ packets and invoke time-reversal symmetry for Phase 2 to obtain $O(d)$ total time with probability $1 - N^{-c}$.

## Sources

- L. G. Valiant, "A scheme for fast parallel communication", *SIAM Journal on Computing* 11(2) (1982), 350–361.
- L. G. Valiant and G. J. Brebner, "Universal schemes for parallel communication", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC 1981)*, 263–277.
- A. Borodin and J. E. Hopcroft, "Routing, merging, and sorting on parallel models of computation", *Journal of Computer and System Sciences* 30(1) (1985), 130–145.
