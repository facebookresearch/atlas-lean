# Production economy and Walrasian equilibrium

A _production economy_ has consumers `$i = 1, \dots, I$`, producers `$j = 1, \dots, J$` and goods `$k = 1, \dots, K$`. Consumer `$i$` has a consumption set `$X_i \subseteq \mathbb{R}^K$`, a utility function `$u_i$` on `$X_i$` (taken as a function on all of `$\mathbb{R}^K$` whose values off `$X_i$` are unrestricted) with values in `$\mathbb{R} \cup \{-\infty\}$`, an endowment `$e_i \in \mathbb{R}^K$` and shares `$\theta_{ij} \ge 0$` in the producers, with `$\sum_i \theta_{ij} = 1$` for every `$j$`. Producer `$j$` has a production set `$Y_j \subseteq \mathbb{R}^K$`. For `$x_i \in X_i$` and `$y_j \in Y_j$` the _excess demand_ is

$$z = \sum_i x_i - \sum_j y_j - \sum_i e_i.$$

A _Walrasian equilibrium_ is a price vector `$\bar p \in \mathbb{R}^K$`, consumption vectors `$\bar x_i \in X_i$` and production vectors `$\bar y_j \in Y_j$` such that:

- `$\bar p \ge 0$` and `$\bar p \ne 0$`;
- each `$\bar x_i$` satisfies `$\bar p \cdot \bar x_i \le \bar p \cdot (e_i + \sum_j \theta_{ij}\bar y_j)$` and maximizes `$u_i$` over the `$x_i \in X_i$` with `$\bar p \cdot x_i \le \bar p \cdot (e_i + \sum_j \theta_{ij}\bar y_j)$`;
- each `$\bar y_j$` maximizes `$\bar p \cdot y_j$` over `$y_j \in Y_j$`;
- the excess demand `$\bar z$` of these vectors satisfies `$\bar z \le 0$` and `$\bar p \cdot \bar z = 0$`.

The economy is _feasible_ if the set

$$A = \bigl\{(x_1, \dots, x_I, y_1, \dots, y_J) : x_i \in X_i, \ y_j \in Y_j, \ z \le 0\bigr\}$$

is nonempty, _strictly feasible_ if some choice of the `$x_i \in X_i$` and `$y_j \in Y_j$` gives `$z < 0$` in every coordinate, and _bounded_ if `$A$` is bounded.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 2, the model with (2.1)–(2.2), Definition 1 (conditions (E1)–(E4)) and Definition 2. Locators are to the published article, read from the copy on the second author's university page, pages 34–35.
