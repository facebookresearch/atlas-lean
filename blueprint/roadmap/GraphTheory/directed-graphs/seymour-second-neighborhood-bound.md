# Seymour's second neighborhood conjecture

Seymour conjectured that every finite nonempty digraph with no loops and no oppositely oriented pair of arcs has a vertex $v$ with at least as many second out-neighbors as first out-neighbors. The first set is $\{w:v\to w\}$; the second is $\{w\ne v:\ v\not\to w,\ \exists u\ (v\to u\to w)\}$. Each vertex counts once, not once per walk. The conjecture is open in general; it holds for tournaments (Fisher 1996, with another proof by Havet and Thomassé 2000), for digraphs of minimum out-degree at most $6$ (Kaneko and Locke 2001), for tournaments minus a star and tournaments minus a subtournament (Fidler and Yuster 2007), and for orientations of triangle-free graphs (Brantner, Brockman, Kay and Snively 2009). An OpenAI preprint, "A proof of Seymour's second-neighborhood conjecture" (2026), with a Lean formalization in the [`openai/math` repository](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/173.md), claims a proof; it has not been refereed.

## Depends on

- Finite oriented loopless relation and exactly-two directed reachability.

## Sources

- J. Brantner, G. Brockman, B. Kay, E. Snively, "Contributions to Seymour's second neighborhood conjecture", *Involve* 2(4) (2009) 387–395: Section 1 (Conjecture 1.1, attributed to Seymour, the tournament case conjectured by Dean and Latka 1995 and proved by Fisher 1996, and the cases of Kaneko and Locke 2001 and Fidler and Yuster 2007) and Theorem 3.2. <https://doi.org/10.2140/involve.2009.2.387>
- F. Havet, S. Thomassé, "Median orders of tournaments: a tool for the second neighborhood problem and Sumner's conjecture", *Journal of Graph Theory* 35 (2000) 244–256: Section 2 (the conjecture, and Fisher's theorem for tournaments) and Theorem 1.
