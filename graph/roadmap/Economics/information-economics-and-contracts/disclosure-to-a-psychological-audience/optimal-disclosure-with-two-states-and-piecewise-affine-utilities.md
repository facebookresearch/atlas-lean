# Optimal disclosure with two states and piecewise affine utilities

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta = \{0, 1\}$, identify a belief with the probability $\nu \in [0, 1]$ of the state $1$, let $A$ be finite, and suppose that for each $a \in A$, $u(a, \cdot) = \min_{i \in I_a} f_{a,i}$ for a finite family $\{f_{a,i}\}_{i \in I_a}$ of distinct affine functions on $[0, 1]$. Then some optimal policy puts full probability on

$$
S = \{0, 1\} \cup \bigcup_{a \in A} \{\nu \in [0, 1] : f_{a,i}(\nu) = f_{a,j}(\nu) \text{ for some distinct } i, j \in I_a\} .
$$

## Proof sketch

For each $a$, the concrete-derivation part of [the method of posterior covers](method-of-posterior-covers.md) makes $\mathcal C_a = \{\{\nu : u(a, \nu) = f_{a,i}(\nu)\} : i \in I_a\}$ a $u(a, \cdot)$-cover, and the common refinement $\mathcal C = \{\bigcap_{a} C_a : C_a \in \mathcal C_a\}$ is a $u(a, \cdot)$-cover for every $a$, hence a $U$-cover by the reduction part. Each member of $\mathcal C$ is a closed interval whose end points are $0$, $1$ or points where two of the functions $f_{a,i}$ for the same $a$ cross, so the outer points of $\mathcal C$ lie in $S$, and the optimal-support part gives an optimal policy supported on them.

The proof uses the optimal-support part of [the method of posterior covers](method-of-posterior-covers.md), linked under Proof depends on.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [The method of posterior covers](method-of-posterior-covers.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Appendix C, Corollary 1, which the source derives from Lemma 4 and Theorem 1, and footnote 13 (the common refinement of covers). Read in the published version.
