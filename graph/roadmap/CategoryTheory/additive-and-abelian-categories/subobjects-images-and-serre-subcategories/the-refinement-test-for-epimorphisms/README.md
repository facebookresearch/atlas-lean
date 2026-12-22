# The refinement test for epimorphisms

For $f:X\to Y$ in an abelian category, $f$ is an epimorphism if and only if every arrow $y:A\to Y$ admits an epimorphism $p:B\to A$ and an arrow $x:B\to X$ with $y\circ p=f\circ x$. The object $B$ and both arrows may depend on $y$.

## Idea

The lift is not required over $A$ itself. Pulling an epimorphism back along $y$ produces exactly the change of source needed for the lifting equation.

## Statements

- [The refinement test for epimorphisms: statement](statement.md) — `CategoryTheory.epi_iff_surjective_up_to_refinements`.
