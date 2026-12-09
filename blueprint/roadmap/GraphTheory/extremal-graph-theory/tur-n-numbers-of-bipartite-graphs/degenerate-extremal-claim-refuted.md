# Negation of the Erdős–Simonovits degeneracy conjecture, as a statement

It is not true that for
every finite simple graph $H$ and every natural number $r \ge 1$ such that $H$ is bipartite and
$r$-degenerate (every nonempty set of vertices contains a vertex with at most $r$ neighbours in that
set), the extremal number $\mathrm{ex}(n; H)$ (the largest number of edges of a simple graph on $n$
vertices containing no copy of $H$) is $O(n^{2 - 1/r})$ as $n \to \infty$.

The construction is claimed in OpenAI's "Ten Advances in Mathematics and Theoretical Computer
Science", Chapter 10, Theorem 1.2 (version of 6 August 2026; a preprint): a connected bipartite
$2$-degenerate graph $H$ with $\mathrm{ex}(n; H) \ge c n^{3/2 + \varepsilon}$ for all large $n$, for
some constants $c > 0$ and $\varepsilon > 0$; erdosproblems.com/146 records the conjecture as
disproved. The preprint attributes the conjecture to Erdős ("a conjecture of Erdős on extremal
numbers of $r$-degenerate graphs", Chapter 10, p. 236); Erdős Problem #146 records it as
"Conjectured by Erdős and Simonovits".

## Sources

- T. F. Bloom, Erdős Problem #146, erdosproblems.com (live page, LaTeX source and forum threads read 2026-10-22), https://www.erdosproblems.com/146 (listed as "disproved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); OpenAI, Ten Advances in Mathematics and Theoretical Computer Science (version of 6 August 2026; a preprint), Chapter 10, Theorem 1.2, p. 237, https://cdn.openai.com/pdf/ten-proofs-oai.pdf. Moved from `OpenConjectures/Combinatorics/ErdosProblem146`.
