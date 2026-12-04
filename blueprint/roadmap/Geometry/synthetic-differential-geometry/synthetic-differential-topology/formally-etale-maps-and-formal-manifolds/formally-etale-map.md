# Formally étale maps

Let $k$ be a commutative ring, let $\mathcal E$ be a cartesian closed category with finite limits,
and let $R$ be a commutative $k$-algebra object of $\mathcal E$. For a class $\mathcal D$ of maps of
$\mathcal E$, a map $f:M\to N$ is **$\mathcal D$-étale** if for every $j:J\to K$ in $\mathcal D$ the square

$$
\begin{array}{ccc}
M^K & \xrightarrow{\;f^K\;} & N^K\\
{\scriptstyle M^j}\downarrow & & \downarrow{\scriptstyle N^j}\\
M^J & \xrightarrow{\;f^J\;} & N^J
\end{array}
$$

is a pullback; equivalently, for every object $X$ and every $j\in\mathcal D$, every commutative
square from $j\times X:J\times X\to K\times X$ to $f$ has a unique diagonal fill-in
$K\times X\to M$. When $\mathcal D$ is the class of base points $1\to\operatorname{Spec}_R(W)$ of the
infinitesimal objects of the Weil algebras $W$ over $k$, the $\mathcal D$-étale maps are called
**formally étale**.

## Depends on

- [The infinitesimal object Spec_R(W) of a Weil algebra](../../kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, (17.1), its parametrized form, and the definition of formally étale maps. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
