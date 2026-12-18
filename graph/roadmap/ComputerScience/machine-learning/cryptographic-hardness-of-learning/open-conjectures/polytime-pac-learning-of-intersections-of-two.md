# Polynomial-time PAC learning of intersections of two halfspaces

Is the class of intersections of two halfspaces over $\{0,1\}^n$ PAC learnable in polynomial time under arbitrary distributions, with improper hypotheses allowed? Neither a polynomial-time algorithm nor hardness under standard assumptions is known, even for two halfspaces.

For $w_1, w_2 \in \mathbb{R}^n$ and $\theta_1, \theta_2 \in \mathbb{R}$, let $f(x) = 1$ if $\langle w_1, x \rangle \ge \theta_1$ and $\langle w_2, x \rangle \ge \theta_2$, and $f(x) = 0$ otherwise, for $x \in \{0,1\}^n$. Let $\mathcal{C}_{n,2}$ be the class of all such $f$. A learner receives independent examples $(x, f(x))$ with $x$ drawn from an unknown distribution $\mathcal{D}$ on $\{0,1\}^n$ and $f \in \mathcal{C}_{n,2}$ unknown, and must output, with probability at least $1 - \delta$, a hypothesis $h$ evaluable in polynomial time with $\Pr_{x \sim \mathcal{D}}[h(x) \ne f(x)] \le \varepsilon$. The question asks whether some learner runs, for every $\mathcal{D}$ and every $f \in \mathcal{C}_{n,2}$, in time

$$
\mathrm{poly}\big(n, 1/\varepsilon, 1/\delta\big).
$$

The same question for $\mathcal{C}_{n,k}$, intersections of $k$ halfspaces, with $k$ any fixed constant, is open as well.

## What would settle it

A polynomial-time learner for $\mathcal{C}_{n,2}$ would answer the question positively. A proof that no such learner exists unless a standard cryptographic or worst-case lattice assumption fails would answer it negatively in the conditional sense the area uses.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. A single halfspace is learnable in polynomial time by linear programming, and the sample complexity of $\mathcal{C}_{n,k}$ is polynomial for constant $k$, since its VC dimension is $O(k n \log k)$ ([halfspaces](../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md), [PAC learnability](../../pac-learning/is-paclearnable-realizable-family-iff-ha.md)); the difficulty is computational. Klivans and Sherstov show that intersections of $n^{\epsilon}$ halfspaces are hard to learn under lattice-based cryptographic assumptions, and Tiegel extends hardness to $\omega(\log \log n)$ halfspaces under worst-case hardness of approximating lattice problems, with unconditional statistical-query lower bounds for $\omega(1)$ halfspaces at polynomial accuracy; Tiegel states that it is not known whether two halfspaces can be learned in polynomial time.

## Depends on

- [Concept class of affine halfspaces](../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md)

## Proof depends on

None.

## Sources

- S. Tiegel, "Improved Hardness Results for Learning Intersections of Halfspaces", arXiv:2402.15995v2.
- A. R. Klivans, A. A. Sherstov, "Cryptographic hardness for learning intersections of halfspaces", Journal of Computer and System Sciences 75(1) (2009), [journal page](https://www.sciencedirect.com/science/article/abs/pii/S0022000008000706).
