# Monotonicity and local character of forcing

Let $\mathcal E$ be an elementary topos, let $\varphi(x)$ be a formula of its Mitchell–Bénabou
language with a free variable $x$ of type $X$, and let $\alpha:U\to X$ be a generalized element.
Write $\Vdash$ for the Kripke–Joyal forcing relation.

- **Monotonicity.** If $U\Vdash\varphi(\alpha)$, then $U'\Vdash\varphi(\alpha\circ f)$ for every
  arrow $f:U'\to U$.
- **Local character.** If $f:U'\to U$ is an epimorphism and $U'\Vdash\varphi(\alpha\circ f)$, then
  $U\Vdash\varphi(\alpha)$.

Both properties hold likewise for formulas with several free variables and for formulas without
free variables.

## Depends on

- [The Kripke–Joyal forcing relation](kripke-joyal-semantics.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §VI.6, the properties "Monotonicity" and "Local
  character" stated after (3), with their proofs.
