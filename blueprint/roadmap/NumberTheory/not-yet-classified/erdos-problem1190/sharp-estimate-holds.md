# Sharp Estimate holds

Claimed to hold (unrefereed): erdosproblems.com/1190 (status solved (Lean)) records eps_m = L(m)^{-1+o(1)} via
the resolution of #202 and the BFV reduction. The pinned plby Erdos1190.lean proves
erdos1190_main: for all eps>0, eventually Lscale(-(1+eps)) <= eps_m <= Lscale(-(1-eps)), with
eps_m the sSup of reciprocal sums over finite moduli sets > m with pairwise disjoint residue
classes, the same set as the local eps; it imports the sorry-free Erdos202.lean (axioms recorded
as propext/choice/Quot.sound). Local strict inequalities follow by applying it at eps/2 since
L(m) -> infinity. Polarity is claimed to hold. Neither file compiled here; the #202 proof is AI-generated and
unrefereed. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: Erdos Problems #1190, https://www.erdosproblems.com/1190; Erdos
Problems #202, https://www.erdosproblems.com/202; plby/lean-proofs Erdos1190.lean at 8822f7d
(imports Erdos202.lean at the same commit),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos1190.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1190`.
