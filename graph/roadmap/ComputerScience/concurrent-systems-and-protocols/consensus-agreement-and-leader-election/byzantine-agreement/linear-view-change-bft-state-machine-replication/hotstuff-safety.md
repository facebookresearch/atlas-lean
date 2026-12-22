# Safety of HotStuff with 3f + 1 replicas

In HotStuff with a fixed set of $n = 3f + 1$ replicas, at most $f$ of them Byzantine, and secure threshold signatures with threshold $k = 2f + 1$, no two correct replicas commit conflicting blocks (blocks neither of which extends the other), regardless of message delays.

## Remarks

The source's claims beyond the statement above. The source proves the statement for Basic HotStuff as Theorem 2 (Section 4.4); it calls the blocks nodes. For Chained HotStuff the PODC paper says that the proof of safety is given in the arXiv version (Section 5), where the theorem is Theorem 5 of Appendix A. The arXiv version is an unrefereed preprint. Theorem 2 rests on Lemma 1: two valid quorum certificates (QCs) of the same type whose nodes conflict have different view numbers.

## Proof sketch

Suppose block $B$ is committed via a three-chain with QCs in views $v, v+1, v+2$. Any two sets of $2f + 1$ of the $3f + 1$ replicas share at least $f + 1$ replicas, hence at least one correct replica. Of the $2f + 1$ votes forming the QC of view $v + 2$, at least $f + 1$ come from correct replicas, which locked on $B$ (or a descendant) when voting, and a correct replica only votes for a conflicting proposal whose justifying QC has view higher than its lock. By induction on views above $v$, every QC formed in a view greater than $v + 2$ certifies a descendant of $B$, since forming it needs a vote from one of these locked replicas; hence any later committed block extends $B$.

The argument above is for Chained HotStuff, which runs the three phases of Basic HotStuff that lead to a commit (prepare, pre-commit, commit) for one block in three consecutive views; the source says that the proof for this case resembles that of Theorem 2 (Section 5). In Basic HotStuff, Lemma 1 holds by the same count: two valid QCs of one type and one view for conflicting nodes would share a correct voter, and no correct replica casts two votes in one phase of a view. For Theorem 2, if correct replicas committed conflicting nodes $w$ and $b$, there would be valid commit QCs for $w$ in a view $v_1$ and for $b$ in a view $v_2$, with $v_1 \ne v_2$ by Lemma 1, say $v_1 < v_2$. Let $v_s$ be the lowest view with $v_1 < v_s \le v_2$ that has a valid prepare QC for a node conflicting with $w$; view $v_2$ has one. Some correct replica $r$ voted for the commit QC of $w$ and for this prepare QC. In view $v_1$ it locked on the pre-commit QC of $w$, and by the minimality of $v_s$ it locks on no pre-commit QC of a node that conflicts with $w$ in a view between $v_1$ and $v_s$. The proposal of view $v_s$ carries the node of this prepare QC, which conflicts with $w$; the source takes it to conflict with the node on which $r$ is locked, so the safety rule fails; its justifying QC cannot have a view above $v_1$, again by minimality, so the liveness rule fails. So $r$ casts no prepare vote in view $v_s$, a contradiction.

## Depends on

- [Chained HotStuff with locking and three-phase commit](hotstuff-protocol-three-phase.md)
- [Quorum certificate from threshold signatures](quorum-certificate-threshold-signatures.md)
- [Basic HotStuff quorum certificates, phases, and safeNode predicate](../byzantine-broadcast-and-quorum-systems/hotstuff-quorum-certificates-and-locking-model.md)

## Proof depends on

- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](../byzantine-broadcast-and-quorum-systems/cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Sources

- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta, I. Abraham, "HotStuff: BFT Consensus with Linearity and Responsiveness", PODC 2019, arXiv:1803.05069, Section 3 (a fixed set of $n = 3f + 1$ replicas, threshold $k = 2f + 1$), Section 4.4 (Lemma 1 and Theorem 2) and Section 5.
- M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta, I. Abraham, "HotStuff: BFT Consensus in the Lens of Blockchain", arXiv:1803.05069v6, 2019, Appendix A (Theorem 5) and the proof of Theorem 2 in Section 4.4 (p. 8). At the step on the lock of the replica $r$, the PODC paper says that the lock on $w$ does not change before the prepare QC of view $v_s$ forms, and this version says so of the lock on the branch that $w$ leads; the proof sketch states the step only for a lock on a node that conflicts with $w$.
