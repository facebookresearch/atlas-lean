# Conjecture refuted

Claimed not to hold (unrefereed): APSSV arXiv:2604.06609 Theorem 5.1: no absolute C with |N_f([alpha,beta)) -
(beta-alpha)d/2pi| <= C sqrt(nu(f) log M(f)); for each N there is f with nu(f)=N+2, M(f)<3 and a
positive real zero of multiplicity N+1. Lean uses closed [a,b]; take [0, pi/d]: count >= N+1,
prediction 1/2, while C sqrt((N+2) log 3) = O(sqrt N), so the local target fails for every C.
Lean root count uses f.roots with multiplicity and arg 0 for positive reals. Polarity refuted.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: Alexeev, Putterman, Sawhney, Sellke, Valiant, Short proofs in combinatorics,
probability and number theory II, Theorem 5.1, https://arxiv.org/abs/2604.06609v1;
plby/lean-proofs Erdos990.lean (same bytes at 1268917 and 8822f7d),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos990.lean;
Erdos Problems #990, https://www.erdosproblems.com/990. Moved from
`OpenConjectures/Combinatorics/ErdosProblem990`.
