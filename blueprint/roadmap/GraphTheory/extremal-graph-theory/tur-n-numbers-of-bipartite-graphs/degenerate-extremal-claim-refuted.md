# Negation of the Erdős–Simonovits degeneracy conjecture, as a statement

This is the statement
that it is not true that for every finite simple graph $H$ and every natural number $r \ge 1$ such
that $H$ is bipartite and $r$-degenerate (every nonempty set of vertices contains a vertex with at
most $r$ neighbours in that set), the extremal number $\mathrm{ex}(n; H)$ (the largest number of
edges of a simple graph on $n$ vertices containing no copy of $H$) is $O(n^{2 - 1/r})$ as
$n \to \infty$.

Erdős Problem #146 attributes the conjecture to Erdős and Simonovits ("Conjectured by Erdős and
Simonovits") and, in its version last edited on 31 August 2026, records: "This was disproved by an
internal model at OpenAI, which constructed a connected bipartite $2$-degenerate $H$ such that
$\mathrm{ex}(n;H)\gg n^{3/2+c}$ for some constant $c>0$." The construction is claimed in OpenAI's
"Ten Advances in Mathematics and Theoretical Computer Science", Chapter 10, Theorem 1.2, p. 237
(version of 6 August 2026; a preprint), which attributes the conjecture to Erdős ("a conjecture of
Erdős on extremal numbers of $r$-degenerate graphs", Chapter 10, p. 236).

The formal proof is adapted from OpenAI's formal development of the chapter. This library's
maintainers checked the formal proof independently on 10 December 2026: its statement matches the
challenge's exactly (compared constant by constant), it uses only the three standard axioms, a
kernel replay of every module in its closure accepted it, and so did a second independent kernel
(nanoda).

## Sources

- T. F. Bloom, Erdős Problem #146, erdosproblems.com (live page, LaTeX source and forum threads read 2026-10-22; the page as last edited on 31 August 2026, read in a stored copy of 29 November 2026), https://www.erdosproblems.com/146; OpenAI, Ten Advances in Mathematics and Theoretical Computer Science (version of 6 August 2026; a preprint), Chapter 10, Theorem 1.2, p. 237, https://cdn.openai.com/pdf/ten-proofs-oai.pdf. Moved from `OpenConjectures/Combinatorics/ErdosProblem146`.
