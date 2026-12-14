# Mixed forward–backward error

Let $f : D \to R$ be a target map between normed spaces and $\hat f : D \to R$ a computed map, let $x \in D$, $y = f(x)$ and
$\hat y = \hat f(x)$, and let $\varepsilon, \delta \ge 0$. The computed value $\hat y$ has *mixed forward–backward error* at most
$(\varepsilon, \delta)$ at $x$ if there are perturbations $\Delta x$ of the input and $\Delta y$ of the output with $x + \Delta x \in D$ and

$$
\hat y + \Delta y = f(x + \Delta x), \qquad \lVert \Delta x \rVert \le \delta \lVert x \rVert, \qquad \lVert \Delta y \rVert \le \varepsilon \lVert y \rVert,
$$

that is, $\hat y$ is almost the right answer for almost the right data. With $\Delta y = 0$ the condition is the backward
one, $\hat y = f(x + \Delta x)$ with $\lVert \Delta x \rVert \le \delta \lVert x \rVert$.

## Remarks

The source's claims beyond the statement above. Lim writes: "an algorithm is said to be *numerically stable* if for any $x \in X$, the computed $\widehat{y}$ satisfies $\widehat{y} + \Delta y = f(x + \Delta x)$, $|\Delta x| \le \delta |x|$, $|\Delta y| \le \epsilon |y|$ (5.1) for some 'small' $\delta$ and $\epsilon$" and "see Figure 2 for a pictorial depiction of numerical stability (= mixed forward-backward stability)" (Lecture 14, Section 5, p. 6).

## Sources

- L.-H. Lim, STAT 309: Mathematical Computations I, Fall 2018, Lecture 14, Section 5 (backward stability and numerical
  stability), eq. (5.1), pp. 5–6. <http://www.stat.uchicago.edu/~lekheng/courses/309f18/notes/lect14.pdf>
