# A simple subquotient detects a step with no intermediate submodule

Let $R$ be an associative ring with identity and $M$ a left $R$-module. Let $A\subseteq B$ be submodules of $M$. Then $B/A$ is a simple left $R$-module if and only if $A\ne B$ and no submodule $C$ of $M$ satisfies $A\subsetneq C\subsetneq B$. Here the denominator of $B/A$ is $A$ viewed inside $B$ via the inclusion $B\hookrightarrow M$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (19.1), p. 112, and proof of Theorem (19.3), p. 113, for simple successive quotients and the insertion of intermediate submodules in a chain over a commutative ring.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.52.11, Tag 00J3](https://stacks.math.columbia.edu/tag/00J3), part (2) and the first step of its proof, for adjacent terms in a maximal chain of a finite-length module over a commutative ring; the pinned test is local to the pair of submodules and does not require finite length.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [covBy_iff_quot_is_simple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L122 "covBy_iff_quot_is_simple").
