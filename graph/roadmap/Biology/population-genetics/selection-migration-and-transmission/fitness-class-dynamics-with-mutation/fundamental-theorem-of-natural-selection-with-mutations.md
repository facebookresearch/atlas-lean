# Fundamental theorem of natural selection with mutations

**Model.** A nonempty finite set of classes has sizes $P_i$, birth rates $b_i$, death rates $d_i$ and [Malthusian fitnesses](malthusian-fitness.md) $m_i = b_i - d_i$, all real; $f_{ij}$ is read as the probability that a birth to a parent of class $j$ produces an offspring of class $i$. No sign or normalisation of $b$, $d$ or $f$ is assumed except where an item states one. The [fitness-class equation](field.md) is

$$\frac{dP_i}{dt} = \sum_{j} b_j f_{ij} P_j - d_i P_i .$$

Write $B_i^{\mathrm{in}} = \sum_j b_j f_{ij} P_j$ for the rate of [births into class $i$](births-in.md), $B_i^{\mathrm{out}} = b_i P_i$ for the rate of [births by its members](births-out.md), $|P| = \sum_i P_i$, $\bar m$ and $\mathrm{Var}(m)$ for the [mean](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/mean-fitness.md) and the [variance](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/fitness-variance.md) of $m$ under the [frequencies](frequency.md) $P/|P|$, and $W$ for the [matrix](fitness-class-matrix.md) with entries $w_{ij} = b_j f_{ij} - d_i \delta_{ij}$. The [mutational term](mutational-term.md) is $\frac{1}{|P|}\sum_i (B_i^{\mathrm{in}} - B_i^{\mathrm{out}})(m_i - \bar m)$.

**Theorem.**

1. The equation is $P' = WP$; without mutation ($f_{ij} = \delta_{ij}$) it is $P_i' = m_i P_i$, independent exponential growth.
2. Let $P$ have the derivative given by the equation at a time $t$ with $|P(t)| \ne 0$. Then $\bar m$ along $P$ has the derivative

    $$\mathrm{Var}(m) + \frac{1}{|P|}\sum_i \bigl(B_i^{\mathrm{in}} - B_i^{\mathrm{out}}\bigr)(m_i - \bar m)$$

    at $t$, everything evaluated at $P(t)$. This needs no sign or normalisation of $b$, $d$ or $f$.
3. Without mutation the mutational term vanishes at every $P$, and the hypotheses of item 2 give the derivative $\mathrm{Var}(m)$: Fisher's fundamental theorem in its Malthusian form.
4. If $\sum_i f_{ij} = 1$ for every $j$, the net birth flux $B^{\mathrm{in}} - B^{\mathrm{out}}$ sums to zero over the classes, so the mutational term is unchanged when $\bar m$ is replaced by any constant: in this sense it is a covariance over the classes between the net birth flux into a class and the class's fitness deviation.
5. $\mathrm{Var}(m) \ge 0$ whenever every $P_i \ge 0$.
6. Let $|P| > 0$. If mutation moves births toward below-average classes, in that $B_i^{\mathrm{in}} - B_i^{\mathrm{out}} \ge 0$ for every class with $m_i < \bar m$ and $\le 0$ for every class with $m_i > \bar m$, then the mutational term is $\le 0$, and $< 0$ when some class with $m_i \ne \bar m$ has $B_i^{\mathrm{in}} \ne B_i^{\mathrm{out}}$.
7. Mean fitness can decrease although $\mathrm{Var}(m) > 0$: there are two-class data with $b, d \ge 0$, $f \ge 0$ and $\sum_i f_{ij} = 1$, and a solution $P$ positive on $[0, \infty)$, whose mean fitness is strictly decreasing there while its fitness variance is positive.
8. **Long-term behaviour.** Let $b \ge 0$, $f \ge 0$ and $\sum_i f_{ij} = 1$ for every $j$. Then the off-diagonal entries of $W$ are nonnegative; the total size grows at the per-capita rate $\bar m$, that is $|P|$ has the derivative $\bar m\,|P|$ wherever $P$ solves the equation and $|P| \ne 0$; and if $W$ is [irreducible](../../../../Analysis/numerical-analysis/stationary-iterative-methods/is-support-irreducible.md), in that its off-diagonal support is strongly connected, there are $\lambda \in \mathbb R$ and $v$ with positive entries such that $Wv = \lambda v$, $\lambda$ is a simple root of the characteristic polynomial of $W$, every other complex eigenvalue $\mu$ of $W$ has $\operatorname{Re}\mu < \lambda$, and every solution on $[0, \infty)$ whose initial value is nonnegative and nonzero satisfies $P(t)/|P(t)| \to v/|v|$, $\bar m(P(t)) \to \lambda$ and $\log|P(t)|/t \to \lambda$ as $t \to \infty$: $\lambda$ is the long-run growth rate of the population.

## Sources

- W. F. Basener, J. C. Sanford, "The fundamental theorem of natural selection with mutations", Journal of Mathematical Biology 76 (2018) 1589–1622, Section 3 (Equations (3.1)–(3.9), Theorem 2) and Section 4 (analytic solutions), <https://doi.org/10.1007/s00285-017-1190-x> (PMC5906570).
