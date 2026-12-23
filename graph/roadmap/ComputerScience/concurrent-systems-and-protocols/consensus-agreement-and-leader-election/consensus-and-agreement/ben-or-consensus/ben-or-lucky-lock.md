# A lucky Ben-Or epoch locks a round

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, if epoch $r \ge 1$ is lucky, then some bit is locked for round $2r+1$ or for round $2r+2$.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Locked rounds in Ben-Or's protocol](ben-or-locked-round.md)
- [Lucky epochs in Ben-Or's protocol](ben-or-lucky-epoch.md)

## Proof depends on

- [Adoption from a proposal in a Ben-Or round](ben-or-adoption.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5.2, Lemma 6 and its proof using Lemma 5 and Figure 2.
