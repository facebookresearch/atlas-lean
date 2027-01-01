# Discrete obstacle formula for the point-source sandpile odometer

Let $d\ge 2$ and $n\ge 1$ be integers. Start with $n$ chips at the origin of $\mathbb Z^d$ and none elsewhere. Write $y\sim x$ if $y=x\pm e_i$ for a standard coordinate vector $e_i$ with $1\le i\le d$. A legal toppling removes $2d$ chips from a site holding at least that many and sends one chip to each of its neighbors. A sequence stabilizes the configuration if every site holds fewer than $2d$ chips at the end. For any finite legal stabilizing sequence, its toppling count $v_n(x)$ at each site $x$ equals the pointwise minimum over all functions $b:\mathbb Z^d\to\mathbb Z_{\ge 0}$ satisfying $n\delta_0+\Delta_1 b\le 2d-1$ at every site, where $\delta_0$ is $1$ at the origin and $0$ elsewhere and $\Delta_1 f(x)=\sum_{y\sim x}(f(y)-f(x))$.

## Depends on

None.

## Proof depends on

- [Chip balance for lattice sandpile topplings](lattice-sandpile-toppling-balance.md)
- [Least-action comparison for lattice sandpiles](lattice-sandpile-least-action.md)

## Sources

- W. Pegden and C. K. Smart, "Convergence of the Abelian sandpile", Duke Mathematical Journal 162 (2013), 627–642, doi:10.1215/00127094-2079677, arXiv:1105.0111v2, Section 1, equation (1.3) and the preceding least-action argument.
