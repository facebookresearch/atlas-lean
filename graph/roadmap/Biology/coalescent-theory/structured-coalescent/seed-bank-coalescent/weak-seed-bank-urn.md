# Space-time urn for the weak seed bank

In the [$m$-step seed-bank model](m-step-seed-bank-model.md), represent each
generation by a cell with one slot for each of its $N$ individuals. Write $b_j$
for the probability of seed age $j$, $1\le j\le m$. A ball in a slot represents
an ancestral line at that individual. At step $k\ge 0$ the window
contains cells $k,\ldots,k+m-1$ in that order. A ball in cell $k+i-1$ has
residual age $i-1$ in the window, for $1\le i\le m$.

Start with a sample of $n$ distinct individuals, $1\le n\le N$. Put a ball in
each sampled slot in the initial window. A sample from the present generation
occupies only cell $0$; a sample including older seeds may occupy several cells.

The **urn process** stops on reaching one ball. Otherwise, slide the window
from $k$ to $k+1$. Balls in cells $k+1,\ldots,k+m-1$ stay in their slots, and
cell $k+m$ enters empty. Relocate every ball from cell $k$ by a fresh independent
parent choice: with probability $b_j$ send it to cell $k+j$, then choose its slot
uniformly there. Keep one ball per occupied slot, whether the arrivals meet a
ball already there or several arrivals choose the same slot. If cell $k$ is
empty, only the window moves.

## Depends on

- [Parent choice in the m-step seed-bank model](m-step-seed-bank-model.md)

## Proof depends on

None.

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, *Coalescent Theory for Seed Bank Models*,
  [Journal of Applied Probability 38(2) (2001), 285–300](https://www2.math.uu.se/~ingekaj/papers).
  [Authors' version of 22 September 2000](https://www2.math.uu.se/~ingekaj/preprints/sb.pdf),
  §2, pp. 3–4 (initial window, relocation, coalescence and stopping rule),
  p. 6 (shift $\sigma$ just after (1)) and Figure 1 (caption p. 17, diagram p. 18).
