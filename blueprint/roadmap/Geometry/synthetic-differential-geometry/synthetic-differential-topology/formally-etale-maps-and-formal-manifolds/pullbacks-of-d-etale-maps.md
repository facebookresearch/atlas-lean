# Pullbacks of D-étale maps

Let $\mathcal E$ be cartesian closed with finite limits, let $\mathcal D$
be an external class of arrows, and consider a pullback square

$$
\begin{array}{ccc}
A'&\longrightarrow&A\\
f'\downarrow&&\downarrow f\\
B'&\xrightarrow{h}&B.
\end{array}
$$

If $f$ is $\mathcal D$-étale, then $f'$ is $\mathcal D$-étale. The condition
is the restriction-square condition for every $j:J\to K$ in $\mathcal D$.
No ring object, KL axiom, or monicity is required.

## Proof sketch

Exponentiation by $J$ and by $K$ preserves the given pullback. Apply the
pullback box lemma to these two squares and the restriction square for
$f$. This gives the restriction square for $f'$ as a pullback.

## Depends on

- [The restriction-square definition of D-étaleness](formally-etale-map.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, (17.2) and the pullback-box argument
  immediately preceding it, in the generic $\mathcal D$ setting.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
