# Zero-knowledge proofs from secure multiparty computation (MPC-in-the-head)

Ishai, Kushilevitz, Ostrovsky and Sahai showed how to turn any secure multiparty protocol into a zero-knowledge proof: the prover simulates all parties in its head, commits to their views, and the verifier checks a few of them.

**Theorem (Ishai–Kushilevitz–Ostrovsky–Sahai, 2009).** Let $R$ be an NP relation, $n \ge 3$, and $2 \le t < n$. Let $\Pi$ be an $n$-party protocol computing $f(x, w_1, \dots, w_n) = R(x, w_1 \oplus \dots \oplus w_n)$, with public input $x$ and private inputs $w_i$, that has perfect correctness and is perfectly $t$-private against semi-honest adversaries. Let $\mathrm{Com}$ be a statistically binding and computationally hiding commitment scheme. In the protocol, the prover with witness $w$ chooses uniform $w_1, \dots, w_n$ with $\bigoplus_i w_i = w$, runs $\Pi$ in its head, and commits to the view of each party (its input, random tape and incoming messages); the verifier picks a uniformly random pair of distinct indices $i \ne j$; the prover opens the two views; and the verifier accepts if both opened parties output $1$, each view is consistent with $x$ and with the next-message functions of $\Pi$ given its input and random tape, and the messages between parties $i$ and $j$ in the two views agree. This protocol is complete, has soundness error at most $1 - 1/\binom{n}{2}$ against any cheating prover, up to the negligible binding error, and is honest-verifier computational zero knowledge. Sequential repetition $\ell$ times reduces the soundness error to $(1 - 1/\binom{n}{2})^{\ell}$ and preserves honest-verifier zero knowledge; this statement claims honest-verifier zero knowledge only. The round count is that of the three-move protocol (commit, challenge, open) with the chosen commitment scheme's commit and open phases counted inside the first and third moves; the simulator outputs the public input $x$, the commitments and the two opened views.

## Expansion

Completeness follows from perfect correctness. For soundness, if $x$ has no witness, then perfect correctness implies that any collection of committed views in which every party outputs $1$ must contain a pair of inconsistent views, since otherwise the views would form a valid execution of $\Pi$ with output $R(x, \bigoplus_i w_i) = 1$; the verifier selects such a pair with probability at least $1/\binom{n}{2}$. For honest-verifier zero knowledge, the simulator uses the $t$-privacy simulator of $\Pi$ for the coalition $\{i, j\}$ to produce two consistent views and commits to dummy values for the other parties, which is indistinguishable by the hiding property. Hiding is essential: a commitment that reveals its plaintext would be binding but would disclose all views and hence the witness.

Key unstated prerequisites needed before this node is ready for formalization:

- Semi-honest $t$-private multiparty protocols with perfect correctness, and views and their pairwise consistency.
- Statistically binding, computationally hiding commitments.
- Honest-verifier zero knowledge and its preservation under sequential repetition (malicious-verifier zero knowledge would require a separate argument, which is not claimed).

## Depends on

- [Goldreich–Micali–Wigderson: zero-knowledge proofs for NP from one-way functions](../../commitment-schemes/commitments-and-zero-knowledge-for-np/gmw-zero-knowledge-for-np.md)

## Proof depends on

- [Goldreich–Micali–Wigderson: zero-knowledge proofs for NP from one-way functions](../../commitment-schemes/commitments-and-zero-knowledge-for-np/gmw-zero-knowledge-for-np.md)
- [Composition theorem for semi-honest multiparty protocols](../../secure-multiparty-computation/semi-honest-mpc-foundations/semi-honest-composition-theorem.md)

## Sources

- Y. Ishai, E. Kushilevitz, R. Ostrovsky and A. Sahai, "Zero-Knowledge Proofs from Secure Multiparty Computation", SIAM J. Comput. 39(3) (2009), 1121–1152, [https://doi.org/10.1137/080725398](https://doi.org/10.1137/080725398) (the basic construction from semi-honest protocols and its soundness and zero-knowledge analysis).
