# Legal Snaky strategy by the thirty-fifth Maker move

Maker and Breaker start from empty finite sets of cells of $\mathbb Z^2$. There exists a policy $\sigma(r,M,B)$, choosing a cell outside $M\cup B$ for **every** remaining-move count $r$ and all finite sets $M,B$, with the following property. In round $k$ (starting from zero), propose $\sigma(35-k,M_k,B_k)$ and add it to $M_k$; then add the proposed reply $\beta_k$ to $B_k$. For any infinite reply list with the first 34 replies unclaimed after their respective Maker moves, Maker's set after the 35th Maker move has cardinality 35, contains an image of $\{(0,0),(1,0),(2,0),(3,0),(3,1),(4,1)\}$ under a square symmetry and translation, and is disjoint from Breaker's set after 34 replies. At each complete round count $k<35$ the two sets are disjoint and Breaker's set has cardinality $k$. No legality is required of the reply after the last Maker move.

## Depends on

- [Play of a Maker policy against a list of replies](play-of-a-maker-policy-against-a-reply-list.md)

## Proof depends on

- [Legal Snaky strategy by the twenty-first Maker move](snaky-legal-strategy-twenty-one-moves.md)

## Expansion

A good expansion gives this theorem its own Lean proof. It should contain:

- the twenty-one-move theorem linked above, stated with the policies, positions and legal reply lists of [Play of a Maker policy against a list of replies](play-of-a-maker-policy-against-a-reply-list.md);
- the comparison of the two counts of remaining moves: in rounds $0,\dots,20$ a play with 35 Maker moves has $r=35-k$ where a play with 21 Maker moves has $r=21-k$;
- the disjointness and cardinality claims, stated once for every policy that always supplies a new cell and every legal reply list.

## Related topics

- [Recursive Snaky certificate data and row invariants](snaky-thirty-five-move-certificate.md): data for certified subgames, meant for a direct construction of a 35-move strategy. The deduction from the 21-move theorem does not use it.

## Sources

- The deduction from the [21-move theorem](snaky-legal-strategy-twenty-one-moves.md) is derived here.
- OpenAI, work on the game Snaky (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
