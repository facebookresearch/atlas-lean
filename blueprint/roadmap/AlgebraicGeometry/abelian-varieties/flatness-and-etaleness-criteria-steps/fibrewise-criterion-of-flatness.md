# Fibrewise criterion of flatness

Let $S$ be a scheme, $X$ and $Y$ schemes locally of finite presentation over $S$ and
$f \colon X \to Y$ a morphism over $S$. Let $x \in X$, $y = f(x)$ and $s \in S$ the image of $x$.
Then $X$ is flat over $S$ at $x$ and $f_s \colon X_s \to Y_s$ is flat at $x$ if and only if $Y$ is
flat over $S$ at $y$ and $f$ is flat at $x$. In particular, if $X$ and $Y$ are flat over $S$, then
$f$ is flat if and only if $f_s$ is flat for every $s \in S$.

On local rings, with $R = \mathcal{O}_{S,s}$, the ring maps are $R \to \mathcal{O}_{Y,y} \to
\mathcal{O}_{X,x}$, and the stalk of $\mathcal{O}_{X_s}$ at $x$ is
$\mathcal{O}_{X,x} / \mathfrak m_s \mathcal{O}_{X,x}$. One implication is the
[criterion for local rings](fibrewise-criterion-of-flatness-finite-presentation-case.md); for the
converse, $\mathcal{O}_{Y,y}$ is then faithfully flat over $R$ and $\mathcal{O}_{X,x}$ flat over
$\mathcal{O}_{Y,y}$, so $\mathcal{O}_{X,x}$ is flat over $R$, and its base change to the fibre is
flat over $\mathcal{O}_{Y_s, y}$.

## Depends on

- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Fibrewise criterion of flatness for local rings, finite presentation case](fibrewise-criterion-of-flatness-finite-presentation-case.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>: More on Morphisms, Theorem 37.16.2
  (Tag 039C), with $\mathcal{F} = \mathcal{O}_X$, the equivalence of its conditions (1) and (2).
- A. Grothendieck, avec la collaboration de J. Dieudonné, *Éléments de géométrie algébrique IV.
  Étude locale des schémas et des morphismes de schémas, troisième partie*, Publications
  Mathématiques de l'IHÉS 28 (1966): Théorème (11.3.10), case 2°, as cited by the node it expands;
  not consulted.
