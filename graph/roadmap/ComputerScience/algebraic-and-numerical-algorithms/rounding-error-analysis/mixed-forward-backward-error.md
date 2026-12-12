# Mixed forward–backward error

Let $f : D \to R$ be a target map between normed spaces and $\hat f : D \to R$ a computed map, let $x \in D$, $y = f(x)$ and
$\hat y = \hat f(x)$, and let $\varepsilon, \delta \ge 0$. The computed value $\hat y$ has *mixed forward–backward error* at most
$(\varepsilon, \delta)$ at $x$ if there are perturbations $\Delta x$ of the input and $\Delta y$ of the output with $x + \Delta x \in D$ and

$$
\hat y + \Delta y = f(x + \Delta x), \qquad \lVert \Delta x \rVert \le \delta \lVert x \rVert, \qquad \lVert \Delta y \rVert \le \varepsilon \lVert y \rVert,
$$

that is, $\hat y$ is almost the right answer for almost the right data. With $\Delta y = 0$ the condition is the backward
one, $\hat y = f(x + \Delta x)$ with $\lVert \Delta x \rVert \le \delta \lVert x \rVert$. Lim calls an algorithm numerically stable, or
mixed forward–backward stable, when its computed values satisfy this condition for every input "for some 'small'
$\delta$ and $\varepsilon$", without quantifying "small".

## Sources

- L.-H. Lim, STAT 309: Mathematical Computations I, Fall 2018, Lecture 14, Section 5 (backward stability and numerical
  stability), eq. (5.1), pp. 5–6, after N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM,
  2002. <http://www.stat.uchicago.edu/~lekheng/courses/309f18/notes/lect14.pdf>
