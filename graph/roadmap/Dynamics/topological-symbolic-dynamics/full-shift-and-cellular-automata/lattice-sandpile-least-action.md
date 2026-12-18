# Least-action comparison for lattice sandpiles

Let $d\ge 2$ be an integer and let $\eta:\mathbb Z^d\to\mathbb Z_{\ge 0}$ be a finitely supported initial chip count. Sites $x$ and $y$ are neighbors, written $y\sim x$, if $y=x\pm e_i$ for a standard coordinate vector $e_i$ with $1\le i\le d$. A toppling is legal only at a site with at least $2d$ chips; it removes $2d$ chips there and sends one to each neighbor. Define the unnormalized lattice Laplacian by $\Delta_1 f(x)=\sum_{y\sim x}(f(y)-f(x))$. If $b:\mathbb Z^d\to\mathbb Z_{\ge 0}$ satisfies $\eta(x)+\Delta_1 b(x)\le 2d-1$ at every site, then in every finite legal toppling sequence from $\eta$ each site $x$ topples at most $b(x)$ times. The comparison function $b$ need not have finite support or be the toppling count of a legal sequence.

## Depends on

None.

## Proof depends on

- [Chip balance for lattice sandpile topplings](lattice-sandpile-toppling-balance.md)

## Sources

- W. Pegden and C. K. Smart, "Convergence of the Abelian sandpile", Duke Mathematical Journal 162 (2013), 627–642, doi:10.1215/00127094-2079677, arXiv:1105.0111v2, Section 1, least-action argument preceding equation (1.3).
