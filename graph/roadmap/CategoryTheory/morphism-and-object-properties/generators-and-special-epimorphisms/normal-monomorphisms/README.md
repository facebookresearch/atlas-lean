# Normal monomorphisms

Let $f:X\to Y$ be an arrow of a category with zero morphisms. A normal monomorphism structure on $f$ specifies an object $Z$ and an arrow $g:Y\to Z$ with $g\circ f=0$. It also exhibits $f$ as a kernel of $g$: for every $h:T\to Y$ with $g\circ h=0$, there is exactly one $u:T\to X$ with $f\circ u=h$.

## Idea

The data specify which arrow has $f$ as its kernel; no global choice of kernels is assumed.

## Statements

- [Normal monomorphisms: definition](statement.md) (`CategoryTheory.NormalMono`)
