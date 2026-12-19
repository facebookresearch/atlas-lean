# Asynchronous renaming with $n + t$ names under $t < n/2$ crash failures

In a completely asynchronous message-passing system of $n$ processors, up to $t < n/2$ of which may crash, processors with distinct names from an unbounded ordered domain can deterministically choose distinct new names from $\{1, \dots, n + t\}$; $n$ names never suffice once a failure is possible, and no new name space works when $n \le 2t$.

**Theorem (Attiya, Bar-Noy, Dolev, Peleg and Reischuk, 1990).** Consider $n \ge 2$ deterministic processors in a completely asynchronous message-passing system: each step of a processor atomically receives at most one message from its unordered buffer, changes state and sends messages; there are no bounds on processor speeds or message delays, and at most $t$ processors fail by stopping. Each processor starts with a distinct original name from an unbounded totally ordered domain, and the algorithm a processor runs depends only on its original name. An algorithm is *$t$-resilient* for a renaming problem with new name space $\{1, \dots, N\}$ if, for every legal input and every run in which at least $n - t$ processors take infinitely many steps and receive all messages sent to them, all these processors decide, and at every finite stage the new names already decided can be extended to a full solution. The *uniqueness* problem requires distinct new names; the *order-preserving* problem requires that $p < q$ implies that the new name of $p$ is smaller than that of $q$. Then:

- If $2t + 1 \le n$ and processors keep cooperating after they decide (a decided processor continues to receive and forward messages forever, so its decision does not end its participation), there is a $t$-resilient algorithm for the uniqueness problem with $N = n + t$.
- There is no $1$-resilient algorithm for the uniqueness problem with $N = n$; hence $N \ge n + 1$ for every $t \ge 1$.
- If $n \le 2t$, there is no $t$-resilient algorithm for either problem with any $N \ge n + 1$; if $t \ge 2$ and every processor must stop after choosing its new name, there is none either.
- Every $t$-resilient algorithm for the order-preserving problem needs $N \ge 2^t (n - t + 1) - 1$, and if $2t + 1 \le n$ there is one with $N = 2^t (n - t + 1) - 1$.

## Expansion

The upper bounds come from algorithms in which each processor repeatedly exchanges a vector of the original names it knows, together with its current suggestion of a new name, and acts only on a *stable vector*, one it has received from $n - t$ processors; each processor's own vector only grows (it is monotone in the containment order), and a vector is propagated by a processor only after it has adopted it; since $n \ge 2t + 1$, any two stable vectors were each received from $n - t$ processors, two such sets share a processor, and the monotonicity of that processor's vector makes the two stable vectors comparable, so stable vectors are totally ordered by containment (intersection alone would not give comparability without per-process monotone vectors). A processor whose rank among the undecided processors of its stable vector is $r \le t + 1$ suggests the $r$-th name not yet suggested in that vector, and it decides once a later stable vector shows that no other processor suggests the same name; intuitively, names suggested by crashed processors waste at most $t$ names, which gives $n + t$. The lower bound $n + 1$ is a valency argument: with exactly $n$ names every renaming algorithm is *splitting* (it maps connected inputs to disconnected sets of decision vectors), and a Fischer–Lynch–Paterson style argument shows that no $1$-resilient splitting algorithm exists. The bound for $n \le 2t$ partitions the processors into two groups of size $t$ that each decide in isolation, choosing original names so that two processors pick the same new name.

Key unstated prerequisites needed before this node is ready for formalization:

- The asynchronous message-passing run model with stopping failures, $t$-admissible runs and the anonymity assumption on algorithms.
- Coordination problems as maps from input vectors to sets of allowed decision vectors, with the extendibility condition on partial decisions.
- Valency and indistinguishability arguments for $1$-resilient splitting algorithms.
- The stable-vector machinery and its total ordering under $n \ge 2t + 1$, with an invariant-based proof of termination.

## Depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [FLP impossibility of asynchronous consensus with agreement, validity and termination](../flp-impossibility.md)

## Sources

- Hagit Attiya, Amotz Bar-Noy, Danny Dolev, David Peleg and Rüdiger Reischuk, "Renaming in an asynchronous environment", *Journal of the ACM* 37(3), 1990, 524–548, [https://doi.org/10.1145/79147.79158](https://doi.org/10.1145/79147.79158) (Section 2 for the model, $t$-resilience and the anonymity assumption; Theorem 7.9 for $n + t$ names; Theorem 3.7 for the impossibility with $n$ names; Theorems 5.1 and 5.2 for $n \le 2t$ and for processors that stop after deciding; Theorems 4.2 and 8.11 for the order-preserving problem; the assumption $2t + 1 \le n$ for the algorithms is stated at the end of Section 5).
