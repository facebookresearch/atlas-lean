# Mutual information required for spherical angular accuracy

Let $(S,Y)$ have any joint law $P$ on two copies of the unit sphere in $\mathbb R^d$, with $S$ uniform and $d\ge2$. For $0<\varepsilon\le1/10$, let $p=P\{\arccos\langle S,Y\rangle\le\varepsilon\}$ and let $v$ be the uniform mass of an angular cap of that radius about a fixed unit vector. In nats, the information required for this success obeys

$$
I(S;Y)=D(P\Vert P_S\otimes P_Y)
\ \ge\ \mathrm{kl}(p\Vert v)
\ \ge\ p\log(1/v)-\log 2.
$$

Here $\mathrm{kl}$ is binary relative entropy. The actual estimate need not be independent of the signal. Independence is used only in the comparison law $P_S\otimes P_Y$, under which the same event has probability $v$ by rotation invariance. In particular $v\le3\cdot4^d\varepsilon^{d-1}$, so success $p\ge 2/3$ requires at least $\tfrac23[(d-1)\log(1/\varepsilon)-\log(3\cdot4^d)]-\log2$ nats whenever the bracket is positive.

## Depends on

- [Sphere Law](sphere-law.md)
- [Angular Error](angular-error.md)
- [Mutual information of a joint probability measure (bits; multiply by the natural logarithm of two for nats)](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Binary relative entropy](../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy.md)

## Proof depends on

- [Data-processing inequality for the Kullback–Leibler divergence](../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Entropy is at most the logarithm of the alphabet size](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Local spherical mass of a terminal accuracy cap](terminal-accuracy-cap-mass.md)

## Proof sketch

Map both laws to the indicator of success. Expanding the binary divergence leaves the term $p\log(1/v)$, a nonnegative term from failure, and the negative of a binary entropy, whose magnitude is at most $\log 2$. For $v$ use the ambient ball estimate with exponent $d-1$ and the chord–angle comparison.

## Sources

- [Mathlib, `InformationTheory.klDiv_map_le`, applied to the indicator of angular success](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/DataProcessing.lean)
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., §§2.3 and 2.6 (relative entropy and the maximum entropy of a binary law).
- [Spherical small balls and chord length](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L138-L193); [invariance of spherical measure under linear isometries](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L211-L242).
