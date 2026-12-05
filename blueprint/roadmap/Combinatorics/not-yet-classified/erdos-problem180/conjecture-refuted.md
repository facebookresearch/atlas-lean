# Conjecture refuted

Resolved false: The Lean conjecture quantifies over every finite nonempty F, so the folklore
counterexample refutes it directly. Checked against the Lean encoding with F = {K_{1,2}, 2K_2}:
every F-free graph has at most one edge, while a perfect matching (K_{1,2}-free, floor(n/2)
edges) and a star K_{1,n-1} (2K_2-free, n-1 edges) defeat any C, n0 for either choice of G.
Single target, refuted, matching resolved_false. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdős Problems #180,
https://www.erdosproblems.com/180; OpenAI, Ten Advances in Mathematics and Theoretical Computer
Science, Chapter 10 (2026), https://cdn.openai.com/pdf/ten-proofs-oai.pdf. Moved from
`OpenConjectures/Combinatorics/ErdosProblem180`.
