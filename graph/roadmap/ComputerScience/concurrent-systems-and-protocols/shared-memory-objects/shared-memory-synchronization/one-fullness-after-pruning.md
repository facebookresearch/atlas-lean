# Full subtrees after pruning 1-valent responses

Let $T'$ result from pruning the full computation tree $T$ of a two-process wait-free binary consensus protocol at any fixed inputs.

For every retained node $s$, being $1$-valent in $T'$ is equivalent to being $1$-valent in $T$. In that case every legal finite continuation from $s$ is in $T'$. In particular, $T'$ is $1$-full.

## Depends on

- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Univalence in a 1-full computation tree](univalence-in-a-one-full-computation-tree.md)

## Proof depends on

None.

## Expansion

Check that every path from a retained node to a decision of $0$ by $P_0$ survives. Then check the pruning test at every descendant of a full-tree $1$-valent node.

## Sources

The equivalence and fullness are derived here from the pruning test.
