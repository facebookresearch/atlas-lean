# Cocartesian lifts detect the Beck–Chevalley mate of a pullback

Let $B$ be a small quasi-category and let $F:B\to\mathrm{Cat}_\infty$ classify a cocartesian fibration $p:E\to B$. For an arrow $u$ of $B$, write $u_!$ for its transport functor under $F$. Fix a pullback square in $B$ with its specified commutativity:

$$
\begin{array}{ccc}
a' & \xrightarrow{k} & b' \\
\downarrow h && \downarrow g \\
a & \xrightarrow{f} & b .
\end{array}
$$

Assume $h_!\dashv h^*$ and $g_!\dashv g^*$, with unit $\eta^g$ and counits $\varepsilon^h,\varepsilon^g$. The exchange map is the mate

$$
\beta:\quad k_!h^*\xrightarrow{\eta^g}g^*g_!k_!h^*
  \xrightarrow{\simeq}g^*f_!h_!h^*\xrightarrow{g^*f_!\varepsilon^h}g^*f_!.
$$

For $x\in E_a$, take $p$-cartesian lifts $\widetilde h:h^*x\to x$ and $\widetilde g:g^*f_!x\to f_!x$ of $h$ and $g$ represented by the specified counits $\varepsilon^h_x:h_!h^*x\to x$ and $\varepsilon^g_{f_!x}:g_!g^*f_!x\to f_!x$, respectively. Here arrows over the base arrows are identified with fiber arrows by the chosen cocartesian transports. Let $\widetilde f:x\to f_!x$ be the $p$-cocartesian lift identified with $1_{f_!x}$ by that transport. Factor $\widetilde f\widetilde h$ through $\widetilde g$ over the specified square to obtain $\widetilde k:h^*x\to g^*f_!x$ over $k$. Then $\beta_x$ is an equivalence if and only if $\widetilde k$ is $p$-cocartesian. Consequently the exchange map is an equivalence precisely when this condition holds for every $x\in E_a$.

## Proof sketch

For each of the two adjunctions, the counit represents the cartesian lift under the cocartesian transport identification. The cartesian property of $\widetilde g$ supplies the factorization over $k$ with its compatibility over the square. Factor $\widetilde k$ through a cocartesian lift of $k$ with source $h^*x$. The resulting arrow in $E_{b'}$ is $k_!h^*x\to g^*f_!x$. Under $g_!\dashv g^*$ its transpose is the transport of $\widetilde f\widetilde h$, namely $g_!k_!h^*x\simeq f_!h_!h^*x\xrightarrow{f_!\varepsilon^h_x}f_!x$. This identifies the arrow with $\beta_x$. The universal property of the cocartesian lift of $k$ makes the fiber arrow an equivalence exactly when $\widetilde k$ is cocartesian. With other cartesian lifts having the same sources, this identification can change by fiber automorphisms; the equivalence test is unchanged.

## Depends on

- [Quasi-categories and inner horn fillers](../../../../Topology/simplicial-homotopy-theory/quasi-category.md)
- [Cocartesian Fibration](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [Is Cocartesian Edge](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/is-cocartesian-edge.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)

## Proof depends on

- [Straightening and base change for dependent families](straightening-dependent-families.md)
- [Mate equivalence in a bicategory](../bicategorical-prerequisites/mates.md)

## Expansion

Identify the cartesian lifts over $h$ and $g$ represented by the counits of the specified right adjoints. Keep the chosen commutativity of the pullback when using the cartesian factorization, and identify its fiber arrow with the displayed unit–counit mate before testing cocartesianness.

## Sources

- Bastiaan Cnossen, Tobias Lenz and Maxime Ramzi, [*Universality of Barwick’s Unfurling Construction*](https://doi.org/10.1093/imrn/rnaf280), *International Mathematics Research Notices* 2025, no. 18, rnaf280. [Checked author version](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/CLR-barwick.pdf), Definition 2.2 and its right-adjointable dual, Definition 3.5(3), and the local square calculation in the proof of Proposition 3.11(1), p. 10.
