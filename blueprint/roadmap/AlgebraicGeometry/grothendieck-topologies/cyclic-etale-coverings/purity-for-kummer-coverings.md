# Purity for Kummer coverings of a nonsingular variety

Let $V$ be a connected nonsingular variety over a field $k$, with function field $K = k(V)$, let
$n \ge 1$ be an integer not divisible by the characteristic of $k$, and let $g \in K^\times$. The
$K$-algebra $L = K[T]/(T^n - g)$ is finite étale, since $T^n - g$ is separable. Let $V'$ be the
normalization of $V$ in $L$, a finite $V$-scheme. Then $V' \to V$ is étale if and only if $n$
divides $\operatorname{ord}_Z(g)$ for every prime divisor $Z$ of $V$.

This is the key step of Milne's proof of his Lemma III.9.2: for the "if", the discrete valuation
ring $\mathcal{O}_{V, Z}$ at the generic point of every prime divisor $Z$ is unramified in $L$, and the
purity theorem of Zariski and Nagata, which Milne cites from SGA 1, X 3.1, extends étaleness from
codimension one; for the "only if", an $n$-th root of $g$ in an unramified extension of
$\mathcal{O}_{V, Z}$ has valuation $\operatorname{ord}_Z(g)/n$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the computation at a prime divisor $Z$ with $\operatorname{ord}_Z(g) = n m$: for a uniformizer
  $\pi$ of $\mathcal{O}_{V, Z}$, $g \pi^{-nm}$ is a unit $u$ and $T \mapsto \pi^m T$ identifies $L$ with
  $K[T]/(T^n - u)$, which is étale over $\mathcal{O}_{V, Z}$ because $n$ and $u$ are units there;
- the purity theorem: for a quasi-finite dominant morphism $f \colon X \to Y$ of integral schemes,
  with $X$ normal and $Y$ regular and locally noetherian, the locus where $f$ is not étale is empty
  or of pure codimension one (SGA 1, X, Théorème 3.1, which is recalled there without proof),
  applied to the connected components of $V'$;
- the converse through the valuations: if $\mathcal{O}_{V, Z}$ is unramified in a factor of $L$ in
  which $T$ is an $n$-th root of $g$, the normalized valuation $w$ there extends
  $\operatorname{ord}_Z$, and $n \, w(T) = \operatorname{ord}_Z(g)$.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter III, Lemma 9.2 and its proof, p. 114.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé X, Théorème de pureté 3.1 (Zariski–Nagata) and Corollaire 3.2, p. 212.
