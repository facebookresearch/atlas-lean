# Reliably learning the ReLU in polynomial time

Goel, Kanade, Klivans and Thaler showed that the rectified linear unit with a bounded weight vector is reliably learnable over the unit ball, avoiding false positives, in time polynomial in the dimension and exponential only in the inverse accuracy.

**Theorem (Goel–Kanade–Klivans–Thaler, 2017).** Let $\mathcal{X} = \{x \in \mathbb{R}^n : \|x\|_2 \le 1\}$ and let $\mathcal{C} = \{x \mapsto \max(0, \langle w, x \rangle) : \|w\|_2 \le 1\}$, a class containing the zero function. For a distribution $D$ on $\mathcal{X} \times [0,1]$ and a hypothesis $h : \mathcal{X} \to [0,1]$ define $L_{=0}(h) = \Pr_D[h(X) \ne 0,\ Y = 0]$ and $L_{>0}(h) = \mathbb{E}_D\bigl[|h(X) - Y|\,\mathbf{1}[Y > 0]\bigr]$, and let $\mathcal{C}^+(D) = \{c \in \mathcal{C} : L_{=0}(c) = 0\}$, which is nonempty. There is an algorithm that, given $0 < \varepsilon, \delta < 1$ and i.i.d. samples from any such $D$, outputs with probability at least $1 - \delta$ a hypothesis $h$ with $L_{=0}(h) \le \varepsilon$ and $L_{>0}(h) \le \inf_{c \in \mathcal{C}^+(D)} L_{>0}(c) + \varepsilon$, in time $2^{O(1/\varepsilon)} \cdot \mathrm{poly}(n, \log(1/\delta))$.

## Expansion

The ReLU restricted to the unit ball is uniformly approximated by low-degree polynomials of $\langle w, x \rangle$: there is a univariate polynomial of degree $O(1/\varepsilon)$ with bounded coefficients approximating $\max(0, t)$ on $[-1, 1]$ within $\varepsilon$. Hence every $c \in \mathcal{C}$ is close to a linear function in the reproducing kernel Hilbert space of a multinomial kernel, with RKHS norm $2^{O(1/\varepsilon)}$. Reliable learning is then reduced to a convex program in this RKHS that minimizes the loss on positive examples subject to near-zero outputs on the zero-labeled examples, solved by kernel methods; Rademacher bounds for the RKHS ball control generalization, and a final clipping and thresholding step turns small outputs on zero-labeled examples into exact zeros.

Key unstated prerequisites needed before this node is ready for formalization:

- Reliable (one-sided) agnostic learning with losses $L_{=0}$ and $L_{>0}$.
- Uniform polynomial approximation of the ReLU on $[-1, 1]$ and the multinomial kernel.
- Rademacher complexity of RKHS balls and convex optimization over them.

## Depends on

- [Learners and agnostic PAC learnability](../../pac-learning/agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](../../pac-learning/agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)
- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)

## Sources

- S. Goel, V. Kanade, A. Klivans and J. Thaler, "Reliably learning the ReLU in polynomial time", Proceedings of the 2017 Conference on Learning Theory (COLT 2017), PMLR 65, 1004–1042, [proceedings.mlr.press](https://proceedings.mlr.press/v65/goel17a.html) (Theorem 3).
