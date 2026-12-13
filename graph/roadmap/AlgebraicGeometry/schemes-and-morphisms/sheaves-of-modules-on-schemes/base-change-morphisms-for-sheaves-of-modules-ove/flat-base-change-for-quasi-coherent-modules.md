# Flat base change for the pushforward of a quasi-coherent module

Consider a cartesian square of schemes

$$
\begin{array}{ccc} X' & \xrightarrow{\ g'\ } & X \\ {\scriptstyle \pi'}\downarrow & & \downarrow{\scriptstyle \pi} \\ T' & \xrightarrow{\ \psi\ } & T \end{array} \qquad X' = X \times_T T',
$$

in which $\psi$ is flat and $\pi$ is quasi-compact and quasi-separated. Let $F$ be a quasi-coherent
$\mathcal{O}_X$-module and $F' = g'^* F$ its pullback to $X'$. Then the base-change morphism

$$
\psi^* \pi_* F \longrightarrow \pi'_* F'
$$

is an isomorphism. In particular, if $T = \operatorname{Spec} A$ and $T' = \operatorname{Spec} B$,
then $H^0(X, F) \otimes_A B = H^0(X', F')$.

## Depends on

- [Base-change morphism for sheaves of modules](base-change-hom.md), for the base-change morphism

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 13 December 2026:
  Lemma 30.5.2 (flat base change), items 1 and 2 in degree $0$ (Tag 02KH),
  <https://stacks.math.columbia.edu/tag/02KH>.
