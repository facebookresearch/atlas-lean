# Well-structured program equivalence

Goldblatt and Jackson show that every variant of propositional dynamic logic that can express program composition, while-do loops and the test fix, which holds at a state when some run of a program from it halts and every halting run ends where it started, has a Π¹₁-hard validity problem, whether or not atomic programs are deterministic. In particular strict deterministic PDL with intersection (SDIPDL), whose decidability the Winter 2008 edition of the Stanford Encyclopedia of Philosophy states as open, is highly undecidable.

- [Program equivalence](program-equivalence.md)
- [The fixed-point test](fixed-point-test.md)
- [The fixed-point test through program equivalence, and program equivalence through intersection](fix-through-program-equivalence.md)
- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)
- [Recurring neon tiling of the quadrant is Σ¹₁-complete](recurring-neon-tiling-is-sigma-1-1-complete.md)
- [Validity in well-structured PDL with the fixed-point test is Π¹₁-hard](validity-with-fix-is-pi-1-1-hard.md)
- [Validity in strict deterministic PDL with intersection is Π¹₁-hard](sdipdl-validity-is-pi-1-1-hard.md)
- [Validity in PDL with program difference is Π¹₁-hard](pdl-with-program-difference-is-pi-1-1-hard.md)
- [Finite validity in well-structured PDL with the fixed-point test is not recursively enumerable](finite-validity-with-fix-is-not-re.md)

The proofs encode tiling problems. For a set of tiles with a start tile and neon tiles, a formula with atomic programs for the four directions of a grid forces a grid of states: fix closes each square of the grid, boxed iterations are written with while loops, and one conjunct demands infinitely many neon tiles on the diagonal. The formula is satisfiable exactly when the tiles have a tiling of the quadrant with the start tile at the origin and infinitely many neon tiles on the diagonal, and then also with atomic programs that are injective partial functions. The result on finite models uses instead the recursive inseparability of the tile sets that tile the plane periodically from those that cannot tile it at all.

The source contrasts these results with others that it cites: strict deterministic PDL, with if-then-else and while-do in place of union and iteration, is PSPACE-complete (Halpern and Reif); PDL with intersection over nondeterministic programs is decidable (Danecki); and deterministic PDL with intersection is highly undecidable (Harel).

## Sources

R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 1, pp. 1–2 (the cited results on deterministic and strict variants of PDL and the open question), Section 2, pp. 2–3 (program equivalence and the fixed-point test), Section 3, pp. 3–4 (Tiling Facts 1 and 2) and Section 4, pp. 4–7 (Theorem 4.1, Corollaries 4.2 and 4.3, and Theorem 4.4).
