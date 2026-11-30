# The tempered Schwartz kernel theorem

For $m\in\mathbb N$, let $\mathcal S_m=\mathcal S(\mathbb R^m;\mathbb C)$ be the space of
smooth complex functions for which all seminorms
$p_{\alpha,\beta}(f)=\sup_x|x^\alpha\partial^\beta f(x)|$ are finite, with their Fréchet
topology. Let $\mathcal S_m'$ be its continuous complex-linear dual with the strong topology
of uniform convergence on bounded subsets.

For every $m,n\in\mathbb N$ and every continuous complex-linear map
$T:\mathcal S_m\to\mathcal S_n'$, there is a unique $K\in\mathcal S_{m+n}'$ such that

$$(Tf)(g)=K\big((x,y)\mapsto f(x)g(y)\big)
           \quad(f\in\mathcal S_m,\ g\in\mathcal S_n).$$

Every such $K$ gives a continuous map $T$ by this formula. The pairing is bilinear, with
no conjugation. The canonical product map also extends to a topological linear isomorphism
$\mathcal S_m\widehat\otimes_\pi\mathcal S_n\cong\mathcal S_{m+n}$.
The cases $m=0$ or $n=0$ use $\mathcal S(\mathbb R^0)=\mathbb C$.

## Idea

Products $f(x)g(y)$ test the two variables independently. Their density in the completed
tensor product lets a continuous kernel be reconstructed from these product tests, and
nuclearity supplies the topology needed for the correspondence.

## Depends on

- [Projective tensor products](../projective-tensor-products/main.md)
- [Nuclear spaces and tensor comparison](../nuclear-spaces/main.md)

## Proof depends on

The required construction steps are recorded in the expansion below.

## Expansion

Separate the Schwartz seminorm topology and completeness, its nuclearity, the completed
tensor identification, and the kernel correspondence in both directions. Make the strong-dual
continuity and complex-linear convention explicit; compare real test functions through
complexification rather than changing the stated pairing.

## Sources

- François Trèves, *Topological Vector Spaces, Distributions and Kernels*.
- Laurent Schwartz, *Théorie des distributions*.
