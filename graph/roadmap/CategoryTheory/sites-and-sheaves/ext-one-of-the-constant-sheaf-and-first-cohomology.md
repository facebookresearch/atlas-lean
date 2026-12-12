# Ext¹ of the constant sheaf and first cohomology

Let $(\mathcal{C}, J)$ be a site and $R$ a ring, with $R$ also written for the constant sheaf of
rings it defines, and let $M$ be a sheaf of $R$-modules. Write $H^1(\mathcal{C}, M)$ for the first
cohomology of $M$, the first right derived functor of global sections on sheaves of $R$-modules.
Then sending a short exact sequence $0 \to M \to E \to R \to 0$ of sheaves of $R$-modules to the
image of $1 \in \Gamma(\mathcal{C}, R)$ under the boundary map
$\Gamma(\mathcal{C}, R) \to H^1(\mathcal{C}, M)$ of its long exact cohomology sequence is a bijection

$$\operatorname{Ext}^1(R, M) \longrightarrow H^1(\mathcal{C}, M).$$

## Remarks

Mathlib's `CategoryTheory.Sheaf.H` is the cohomology of abelian sheaves; identifying it with the
$H^1$ here when $R = \mathbb{Z}$ is a separate comparison, not stated on this page.

## Sources

- The Stacks Project, Lemma 21.5.1 (Tag 03F1), <https://stacks.math.columbia.edu/tag/03F1>: for a
  ringed site $(\mathcal{C}, \mathcal{O})$ and a sheaf of $\mathcal{O}$-modules $\mathcal{F}$, the
  canonical bijection from $\operatorname{Ext}^1$ of $\mathcal{O}$ by $\mathcal{F}$ in
  $\mathcal{O}$-modules to $H^1(\mathcal{C}, \mathcal{F})$, sending an extension to the image of $1$;
  here $\mathcal{O}$ is the constant sheaf $R$.
