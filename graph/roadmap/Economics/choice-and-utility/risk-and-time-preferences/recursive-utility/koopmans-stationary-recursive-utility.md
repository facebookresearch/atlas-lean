# Koopmans's stationary recursive utility theorem

Continuity, sensitivity, limited noncomplementarity and stationarity force a utility function on infinite consumption programs to be recursive: today's utility is an increasing function of current felicity and of the utility of the remaining program.

**Setting.** Let $X \subseteq \mathbb{R}^m$ be nonempty, compact and convex, the set of one-period consumption vectors. A *program* is a sequence $x = (x_1, x_2, \dots)$ with $x_t \in X$; the program space $X^{\mathbb{N}}$ carries the metric $d(x, y) = \sup_{t \ge 1} \lVert x_t - y_t \rVert$. The *shift* of $x$ is $\sigma x = (x_2, x_3, \dots)$, and for $a \in X$ and a program $y$, $(a, y)$ is the program $(a, y_1, y_2, \dots)$, so that $x = (x_1, \sigma x)$. The postulates on a function $U\colon X^{\mathbb{N}} \to \mathbb{R}$ are:

- **K1 (continuity)** $U$ is continuous for the metric $d$.
- **K2 (sensitivity)** There are $a, a' \in X$ and a program $y$ with $U(a, y) \ne U(a', y)$.
- **K3 (limited noncomplementarity)** For all $a, a' \in X$ and all programs $y, y'$: $U(a, y) \ge U(a', y) \iff U(a, y') \ge U(a', y')$, and $U(a, y) \ge U(a, y') \iff U(a', y) \ge U(a', y')$.
- **K4 (stationarity)** There is $\bar{a} \in X$ such that for all programs $y, y'$: $U(\bar{a}, y) \ge U(\bar{a}, y') \iff U(y) \ge U(y')$.
- **K5 (extreme programs)** There are programs $\underline{x}, \overline{x}$ with $U(\underline{x}) \le U(x) \le U(\overline{x})$ for every program $x$.

**Theorem (Koopmans 1960).** If $U\colon X^{\mathbb{N}} \to \mathbb{R}$ satisfies K1–K5, then there exist a continuous nonconstant $u\colon X \to \mathbb{R}$ and a continuous function $V\colon u(X) \times U(X^{\mathbb{N}}) \to \mathbb{R}$, strictly increasing in each argument, such that for every program $x$

$$U(x) = V\big(u(x_1), U(\sigma x)\big).$$

## Proof sketch

Fix a program $y^0$ and set $u(a) = U(a, y^0)$, which is continuous by K1 and nonconstant by K2 and K3. By the first half of K3, $u(a) \ge u(a')$ if and only if $U(a, y) \ge U(a', y)$ for every program $y$. By K4 and the second half of K3, for every $a \in X$ we have $U(a, y) \ge U(a, y')$ if and only if $U(y) \ge U(y')$. Hence $U(a, y)$ depends only on the pair $(u(a), U(y))$, which defines $V$ on $u(X) \times U(X^{\mathbb{N}})$, and the two equivalences make $V$ strictly increasing in each argument. Since $X$ and $X^{\mathbb{N}}$ are path connected, $u(X)$ and $U(X^{\mathbb{N}})$ are intervals, and each section of $V$ maps an interval onto an interval (the image of the connected set $\{a\} \times X^{\mathbb{N}}$ or $X \times \{y\}$ under $U$). A strictly increasing function from an interval onto an interval is continuous, so $V$ is separately continuous, and a function on a product of intervals that is monotone and continuous in each variable separately is jointly continuous.

## Sources

- Tjalling C. Koopmans, *Stationary Ordinal Utility and Impatience*, *Econometrica* 28(2):287–309, 1960, [doi:10.2307/1907722](https://doi.org/10.2307/1907722), Postulates P1–P5 (the five postulates on a utility function for programs) and p. 292 (the recursive form they imply) (not read; unverified).
- David K. Backus, Bryan R. Routledge, and Stanley E. Zin, *Recursive Preferences*, revised December 5, 2005, prepared for *The New Palgrave Dictionary of Economics*, 2nd ed., Palgrave Macmillan, 2008, [archive.nyu.edu/bitstream/2451/26114/2/5-19.pdf](http://archive.nyu.edu/bitstream/2451/26114/2/5-19.pdf), Section 3 (Koopmans's stationary recursive preferences $U_t = V(c_t, U_{t+1})$ with a time aggregator $V$, derived by Koopmans 1960 from conditions on a utility function of consumption sequences).
