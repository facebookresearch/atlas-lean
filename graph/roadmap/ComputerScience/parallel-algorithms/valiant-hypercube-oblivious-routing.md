# Valiant's theorem: two-phase randomized oblivious O(log N) permutation routing on the hypercube

While every deterministic oblivious permutation-routing algorithm on the $d$-dimensional hypercube ($N = 2^d$ nodes) requires $\Omega(\sqrt{N} / d^{3/2})$ steps in the worst case (Borodin and Hopcroft, 1985), Valiant's two-phase randomized oblivious routing delivers every permutation in $O(\log N)$ steps with overwhelming probability.

**Theorem (Valiant, 1982, Sections 2–4, pp. 351–354).** Consider synchronous store-and-forward permutation routing on the $d$-dimensional hypercube $Q_d$ ($N = 2^d$ nodes, bidirectional edges), where each node $v \in \{0, 1\}^d$ holds one packet destined for $\pi(v)$ for an arbitrary worst-case permutation $\pi \in S_N$ and at most one packet traverses each directed edge per synchronous step (under any work-conserving queueing discipline at each edge). Under Valiant's two-phase oblivious routing algorithm running two consecutive separated phases:

- **Phase A:** each packet independently chooses a uniformly random ordering of the $d$ dimensions and, considering each dimension in turn, independently flips that coordinate with probability $1/2$ (joining that edge's queue if flipped), thereby delivering every packet to an independent uniformly random intermediate node $r(v) \in \{0, 1\}^d$;
- **Phase B:** after Phase A completes (so all edge queues are empty), each packet routes from $r(v)$ to $\pi(v)$ by choosing at each step a uniformly random dimension among those in which its current node still differs from $\pi(v)$.

Then for every constant $c > 0$, there exists $K = K(c)$ such that for every permutation $\pi$, both phases complete and all $N$ packets reach their destinations within $K d = O(\log N)$ steps with probability at least $1 - N^{-c}$.

## Depends on

- [Hypercube graph](../../GraphTheory/extremal-graph-theory/tur-n-problems-in-the-hypercube/hypercube-graph.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize Valiant's two separated synchronized phases on the $d$-dimensional hypercube $Q_d$ (Valiant, 1982, Sections 2–4, pp. 351–359) and prove the delay bound for work-conserving edge queues along paths that never reuse a dimension: the queueing delay of a fixed packet $p$ along its route $P$ is bounded by the total number of packets traversing edges along $P$ (or by Valiant's Section 4 Lemma 1–3 analysis of overlapping routes under random dimension orders). Prove: (1) in Phase A, each packet's independent random dimension ordering and unbiased bit flips yield an independent uniformly random destination $r(v)$ and expected congestion $O(1)$ per directed edge, giving expected intersecting-packet count $O(d)$ along $P$; (2) apply [multiplicative Chernoff bounds](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md) and a union bound over all $N = 2^d$ packets to show Phase A terminates in $O(d)$ steps with probability $1 - N^{-\Omega(1)}$; and (3) run Phase B from the resulting independent random start nodes (by symmetry/time reversal of Phase A) with all queues initially empty to finish in $O(d)$ additional steps with probability at least $1 - N^{-c}$.

## Sources

- L. G. Valiant, "A scheme for fast parallel communication", *SIAM Journal on Computing* 11(2) (1982), 350–361, Sections 2–4 (pp. 351–359).
- L. G. Valiant and G. J. Brebner, "Universal schemes for parallel communication", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC 1981)*, 263–277.
- A. Borodin and J. E. Hopcroft, "Routing, merging, and sorting on parallel models of computation", *Journal of Computer and System Sciences* 30(1) (1985), 130–145.
