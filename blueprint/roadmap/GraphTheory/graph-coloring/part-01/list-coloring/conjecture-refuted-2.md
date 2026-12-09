# Negation of Iradmusa's Conjecture 1 on partial list coloring, as a statement

The statement that
there exist a finite simple graph `G` with choice number `χ_ℓ` (`G.IsChoiceNumber χ_ℓ`) and natural
numbers `r` and `s` with `1 ≤ r ≤ s ≤ χ_ℓ` such that
`(lambdaMin G r : ℚ) / r < (lambdaMin G s : ℚ) / s`, where `lambdaMin G t` is the least, over all
assignments of lists of `t` colors to the vertices of `G`, of the largest number of vertices that
can be properly colored from their lists.

Iradmusa (2010, p. 21) states, as "a new conjecture which is a generalization of the AGH conjecture"
of Albertson, Grossman and Haas, his Conjecture 1: for a graph $G$ and
$1 \le r \le s \le \chi_\ell(G)$, where $\chi_\ell(G)$ is the list chromatic number,
$\lambda_r(G)/r \ge \lambda_s(G)/s$, where $\lambda_t(G)$ is `lambdaMin G t`. He writes (p. 22,
Remark 2) that "the AGH conjecture is a special case of Conjecture 1", and states that "Conjecture 1
holds when $r | s$" (Remark 1) and that "Conjecture 1 is true for at least half of the elements of
the set" of pairs $(r, s)$ with $1 \le r \le s \le \chi_\ell(G)$ (Theorem 2). Kaul, Mudrock and
Pelsmajer (2021, §1.1) write: "While the Partial List Coloring Conjecture is still open, some weaker
general lower bounds are known". The unrefereed preprint J. A. Noel, "The Partial List Colouring
Conjecture is False", arXiv:2609.23291v1 (20 September 2026), states as Theorem 1.1: "There exists a
graph $G$ with $14$ vertices and list chromatic number equal to $3$ and a $2$-list assignment $L$ of
$G$ such that at most $9$ vertices of $G$ can be properly coloured from $L$", and in its abstract:
"This disproves the Partial List Colouring Conjecture of Albertson, Grossman and Haas."

As of 7 December 2026, the Lean statement
`MathlibExt.GraphTheory.PartialListColoringWanted.conjecture_refuted` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- M. N. Iradmusa, A note on partial list coloring, Australas. J. Combin. 46 (2010), 19–24, Conjecture 1 (p. 21), Remarks 1–2 and Theorem 2 (p. 22), https://ajc.maths.uq.edu.au/download/46/ajc_v46_p019.pdf; H. Kaul, J. A. Mudrock and M. J. Pelsmajer, Partial DP-coloring of graphs, Discrete Math. 344(4) (2021), 112306, §1.1, https://doi.org/10.1016/j.disc.2021.112306 (quoted from arXiv:2003.02687v2, p. 2); J. A. Noel, The Partial List Colouring Conjecture is False, arXiv:2609.23291v1 (2026), Theorem 1.1 and abstract, https://arxiv.org/abs/2609.23291v1.
