# Chromatic fracture square

For every spectrum $X$ and $n\geq 1$, the natural square
given by the localization maps

$$
\begin{array}{ccc}
 L_nX & \longrightarrow & L_{K(n)}X \\
 \downarrow && \downarrow \\
 L_{n-1}X & \longrightarrow & L_{n-1}L_{K(n)}X
\end{array}
$$

is a homotopy pullback, where $L_i=L_{E(i)}$. The square reconstructs
the height-at-most-$n$ localization from its lower-height and
height-$n$ localizations together with their overlap.

## Proof sketch

Since $K(n)$ is $E(n-1)$-acyclic, the smashing formula implies
$K(n)\wedge L_{n-1}Y\simeq L_{n-1}K(n)\wedge Y\simeq 0$
for every spectrum $Y$. Form the pullback of the other three terms.
All three are $E(n)$-local and hence so is the pullback. After
smashing the square with $E(n-1)$, the localization maps on
both vertical sides become equivalences. After smashing with
$K(n)$, the bottom terms vanish and the top localization map
becomes an equivalence. Smash products preserve pullbacks
of spectra, so the map from $X$ to the pullback passes both
tests for an $E(n)$-equivalence by the Bousfield class formula.

## Depends on

- [Chromatic localization](chromatic-localization.md)

## Proof depends on

- [Bousfield class of Johnson–Wilson theory](johnson-wilson-bousfield-class.md), for the two tests for an $E(n)$-equivalence.
- [Morava K-theories at distinct heights are smash orthogonal](morava-k-orthogonality.md), to make $K(n)$ $E(n-1)$-acyclic.
- [Johnson–Wilson localization is smashing](chromatic-smash-product-theorem.md), to pass this vanishing to $L_{n-1}Y$ for arbitrary $Y$.

## Sources

- Jacob Lurie, [*The Bousfield Classes of E(n) and K(n)*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture23.pdf), Lecture 23, Theorem 4, Proposition 5 and Lemma 6.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Theorems 7.3.2(d)–(e) and 7.5.6, for the Bousfield class and smashing inputs.
