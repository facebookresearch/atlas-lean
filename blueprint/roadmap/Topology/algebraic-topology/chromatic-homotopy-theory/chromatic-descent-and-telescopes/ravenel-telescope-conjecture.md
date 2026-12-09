# Ravenel telescope conjecture

For a fixed prime $p$ and chromatic height $n \ge 0$, Ravenel's telescope conjecture asserts that the canonical map $L_{T(n)} X \to L_{K(n)} X$ is an equivalence for every spectrum $X$ (equivalently $\langle T(n) \rangle = \langle K(n) \rangle$; combined across heights $0 \le k \le n$, equivalently $L_n^f \simeq L_n$). It holds for $n = 0$ and $n = 1$.

Fix a prime $p$ and an integer $n \ge 0$. **Ravenel's telescope conjecture** at $(p, n)$ is the statement that any (and hence all) of the following equivalent conditions hold:

1. The Bousfield class of the height-$n$ mapping telescope coincides with the Bousfield class of Morava $K$-theory:

$$
\langle T(n) \rangle = \langle K(n) \rangle.
$$

2. For every spectrum $X$, the canonical localization comparison $L_{T(n)} X \to L_{K(n)} X$ is an equivalence (equivalently, the mapping telescope $v^{-1} F$ of a $v_n$-self-map on a finite $p$-local type-$n$ spectrum $F$ is $K(n)$-local, or equivalently $E(n)$-local).

When taken across all heights $0 \le k \le n$ simultaneously, conditions (1)–(2) are equivalent to the natural equivalence $L_n^f \xrightarrow{\sim} L_n$ of smashing localizations. At height $n = 0$, $T(0) = K(0) = H\mathbb{Q}$ so the statement holds tautologically; at height $n = 1$, it holds for every prime $p$ by the height-$1$ telescope theorem of Miller and Mahowald.

## Expansion

Break the supporting infrastructure into: (1) equivalence of $\langle T(n) \rangle = \langle K(n) \rangle$ with $L_{T(n)} \simeq L_{K(n)}$ and with $K(n)$-locality of a height-$n$ telescope $v^{-1} F$ (Ravenel 1992, Chapter 7; Hovey–Strickland 1999, Section 6); (2) equivalence of the all-heights-$\le n$ form with $L_n^f \simeq L_n$ via the chromatic fracture square and smashingness; and (3) verification of the $n = 0$ and $n = 1$ cases.

## Depends on

- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Chromatic localization](../chromatic-localization.md)
- [Height-one telescope theorem](height-one-telescope-theorem.md)

## Proof depends on

- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Chromatic fracture square](../chromatic-fracture-square.md)
- [Height-one telescope theorem](height-one-telescope-theorem.md)

## Sources

- D. C. Ravenel, [“Localization with respect to certain periodic homology theories”](https://doi.org/10.2307/2374308), *American Journal of Mathematics* **106** (1984), 351–414, Conjecture 10.5.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://doi.org/10.1515/9781400882489), Annals of Mathematics Studies **128**, Princeton University Press, 1992, Chapter 1, Conjecture 1.5.7, and Chapter 7, Section 7.5.
