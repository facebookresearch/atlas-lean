# Loewe additivity consistency condition

Let two compounds have dose–response curves $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ that are continuous and strictly monotone (increasing or decreasing) on doses $x \ge 0$, with equal zero-dose responses $f_1(0)=f_2(0)$ and a common finite limit $L\in\mathbb R$ as dose tends to infinity. Write $X_1$ and $X_2$ for the inverses of $f_1$ and $f_2$ on doses $x \ge 0$. Then every dose $x_2 \ge 0$ has a **response-equivalent dose** $x_1^{\mathrm{equiv}}(x_2) \ge 0$ of the other compound, the only dose $x_1 \ge 0$ with $f_1(x_1) = f_2(x_2)$, and likewise every dose $x_1 \ge 0$:

$$x_1^{\mathrm{equiv}}(x_2) = X_1\big(f_2(x_2)\big), \qquad x_2^{\mathrm{equiv}}(x_1) = X_2\big(f_1(x_1)\big).$$

Replacing one dose by its equivalent in the other compound defines two explicit Loewe-additive null response surfaces

$$f_{2\to1}(x_1,x_2) = f_1\big(x_1 + X_1(f_2(x_2))\big), \qquad f_{1\to2}(x_1,x_2) = f_2\big(X_2(f_1(x_1)) + x_2\big).$$

The **Loewe additivity consistency condition** (LACC) requires that the exchange direction be irrelevant:

$$f_{2\to1}(x_1,x_2) = f_{1\to2}(x_1,x_2) \qquad \text{for all } x_1, x_2 \ge 0.$$

**Theorem.** For curves $f_1, f_2$ as above, the LACC is equivalent to conversion between the two compounds by a single positive factor $c$, independent of the dose:

$$x_1^{\mathrm{equiv}}(x_2) = c\, x_2, \qquad x_2^{\mathrm{equiv}}(x_1) = x_1 / c \qquad \text{for all } x_1, x_2 \ge 0.$$

Equivalently, there is $c > 0$ with $\log x_1^{\mathrm{equiv}}(x_2) = \log c + \log x_2$ for all $x_2 > 0$; equivalently, the two curves are horizontal shifts of each other on the log-dose axis: there is $c > 0$ with $f_2(e^u) = f_1(e^{\log c + u})$ for every real $u$.

For Hill curves, $f(x) = y_\infty + (y_0 - y_\infty)/(1 + (x/e)^s)$ for doses $x \ge 0$, with $e > 0$, $s > 0$ and $y_0 \ne y_\infty$, each curve is continuous and strictly monotone on doses $x \ge 0$, with $f(0) = y_0$ and limit $y_\infty$. For $x\ge0$ this is the [baseline-plus-increment Hill response](../pharmacodynamic-response-models/response.md) with baseline $y_0$, increment $y_\infty-y_0$, half-saturation concentration $e$ and Hill coefficient $s$. Two Hill curves are horizontal shifts of each other on the log-dose axis if and only if they have the same baseline $y_0$, the same limiting response $y_\infty$ and the same slope $s$, and then $c = e_1/e_2$. So two Hill curves with the same $y_0$ and $y_\infty$ satisfy the LACC if and only if their slopes are equal, and then $x_1^{\mathrm{equiv}}(x_2) = (e_1/e_2)\, x_2$ for $x_2 \ge 0$.

**Corollary.** If the LACC holds, with $c$ as in the theorem, then for all $x_1, x_2 \ge 0$ both surfaces equal $f_1(x_1 + c\,x_2) = f_2(x_1/c + x_2)$. For every response $y$ that $f_1$ takes at a dose $x \ge 0$, the isobole $\{x_1, x_2 \ge 0 : f_{2\to1}(x_1, x_2) = y\}$ is the segment $x_1 + c\,x_2 = X_1(y)$. The nondegenerate isoboles lie on parallel lines; at the baseline the isobole is just $(0,0)$. Use $a/0=0$ in the general isobole equation: the baseline has $X_1(y)=X_2(y)=0$ and never solves it. At every dose pair $x_1, x_2 \ge 0$ other than $x_1 = x_2 = 0$, where its left side vanishes and it has no solution, such a $y$ solves the general isobole equation $x_1/X_1(y) + x_2/X_2(y) = 1$ if and only if $y = f_{2\to1}(x_1, x_2)$: the general isobole surface $f_{\mathrm{GI}}$ that this equation defines there coincides with $f_{2\to1} = f_{1\to2}$.

## Remarks

The source's claims beyond the statement above. The source assumes twice continuously differentiable curves (Section 2.1.1). It argues that the consistency condition asks for a very particular relation between the two curves, which practice is likely to violate (Section 2.3), and it reports that the condition is mostly violated in two drug-screening data sets of non-interacting combinations (Abstract and Section 4). For that case it proposes the arithmetic mean of $f_{2\to1}$ and $f_{1\to2}$, the explicit mean equation, as a symmetric null reference model that stays close to the general isobole equation when the condition is only mildly violated (Section 2.3.1, Eq. (13)).

## Sources

- S. Lederer, T. M. H. Dijkstra and T. Heskes, "Additive dose response models: explicit formulation and the Loewe additivity consistency condition", Frontiers in Pharmacology 9 (2018), 31, Section 2.1.1, Eq. (1) (monotone, twice continuously differentiable dose–response curves and the Hill curve), Section 2.1.3, Eq. (3) (the general isobole equation), Section 2.2, Eqs. (4)–(11), Theorem 1, Corollary 1 and the Hill-curve case (Section 2.2.2), <https://doi.org/10.3389/fphar.2018.00031>, PMCID: PMC5808155.
