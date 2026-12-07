# Main Irrationality holds

Claimed to hold (unrefereed): Both targets hold. Barreto-Kang-Kim-Kovac-Zhang prove irrationality whenever
limsup a_n^{1/phi^n}=inf (Aletheia solved the original liminf a_n^{1/2^n}>1 case); a_n >=
c^{2^n} with c>1 gives a_n^{1/phi^n} -> inf. Lean details checked. GrowthCondition (exists c>1,
eventually c <= a_n^{1/2^n}) is liminf>1. Strict monotonicity over Z allows finitely many
nonpositive initial terms, which change the tsum only by a rational amount (1/0=0) without
affecting summability or irrationality of the positive tail. rapidGrowthCase follows: a_{n+1} >=
C a_n^2 with a_n -> inf gives liminf a_n^{1/2^n} > 1. This records external mathematics; no
external Lean proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target
mainIrrationality is claimed to hold. Both targets hold. Barreto-Kang-Kim-Kovac-Zhang prove irrationality
whenever limsup a_n^{1/phi^n}=inf (Aletheia solved the original liminf a_n^{1/2^n}>1 case); a_n
>= c^{2^n} with c>1 gives a_n^{1/phi^n} -> inf. Lean details checked. GrowthCondition (exists
c>1, eventually c <= a_n^{1/2^n}) is liminf>1. Strict monotonicity over Z allows finitely many
nonpositive initial terms, which change the tsum only by a rational amount (1/0=0) without
affecting summability or irrationality of the positive tail. rapidGrowthCase follows: a_{n+1} >=
C a_n^2 with a_n -> inf gives liminf a_n^{1/2^n} > 1. Source: K. Barreto, J. Kang, S.-H. Kim, V.
Kovac, S. Zhang, Irrationality of rapidly converging series: a problem of Erdos and Graham,
arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442; T. Feng et al., Semi-Autonomous
Mathematics Discovery with Gemini: a case study on the Erdos problems, arXiv:2601.22401 (2026),
https://arxiv.org/abs/2601.22401; Erdos Problems #1051, https://www.erdosproblems.com/1051.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1051`.
