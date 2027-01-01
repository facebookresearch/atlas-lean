# Conditional entropy vanishes along refining generators

Let $(X,\mathcal B,\mu)$ be a probability space, $P$ a finite measurable partition of $X$, and $(Q_n)_{n\ge 0}$ a sequence of finite measurable partitions of $X$. Assume each atom of $Q_{n+1}$ is contained in an atom of $Q_n$ and the atoms of all the $Q_n$ together generate $\mathcal B$. Then $\lim_{n\to\infty}H_\mu(P\mid Q_n)=0$, where $H_\mu(P\mid Q_n)$ is the conditional entropy, in natural logarithms, of the $P$-atom label given the $Q_n$-atom label for a point sampled from $\mu$.

## Depends on

- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Approximation in measure by a generating algebra](generating-algebra-approximation.md)

## Sources

- Y. Benoist and F. Paulin, Systèmes dynamiques élémentaires, École normale supérieure course notes (2000–2003), https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf (PDF SHA-256 prefix edd667791e6dd12d), Proposition 9.7, pp. 87–88.
