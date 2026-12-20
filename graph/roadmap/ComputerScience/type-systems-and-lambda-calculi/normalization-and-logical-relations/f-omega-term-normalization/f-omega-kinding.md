# Contexts and kinding in F-omega

Fix a kind signature. A context $\Gamma$ is a finite map assigning kinds to type variables
and raw types to term variables. Extension by a declaration, written $\Gamma,t{:}K$ or
$\Gamma,x{:}A$, requires a variable not already in the map. Types in the map are taken up to
renaming bound variables.

Context validity and the judgment $\Gamma\vdash A:K$ that a raw type $A$ has kind $K$ are
generated together by the following rules. Here $A,B$ range over raw types and $K,L$ over kinds.

- The empty context is valid. A valid context can be extended by a type variable $t$ of any
  kind $K$. From $\Gamma\vdash A:\star$ one may form the valid context $\Gamma,x{:}A$.
- In a valid context, a declared type variable has the kind given by the context and a type
  constant has the kind given by the signature.
- From $\Gamma,t{:}K\vdash B:L$ infer $\Gamma\vdash (\lambda t{:}K.\,B):K\to L$,
  provided $t$ is not free in any type assigned to a term variable in $\Gamma$.
- From $\Gamma\vdash A:K\to L$ and $\Gamma\vdash B:K$ infer $\Gamma\vdash A\,B:L$.
- Two types of kind $\star$ in $\Gamma$ form an arrow type of kind $\star$ there.
  If $\Gamma\vdash A:K\to\star$, then $\Gamma\vdash \Pi_K A:\star$.

A term signature $\Theta$ is admissible for typing when every constant $c$ in its domain
satisfies $\varnothing\vdash\Theta(c):\star$, with $\varnothing$ the empty context.

## Depends on

- [Syntax and signatures of F-omega](f-omega-syntax.md)

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), §14, Definitions 14.1–14.4 and the restriction on the term signature on p. 50.
