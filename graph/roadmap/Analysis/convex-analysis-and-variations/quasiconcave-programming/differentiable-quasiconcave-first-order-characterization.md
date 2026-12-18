# First-order characterization of differentiable quasiconcave functions

Let $C \subseteq \mathbb{R}^n$ be an open convex set and let $f : C \to \mathbb{R}$ be differentiable on $C$. Call $f$ **quasiconcave** on $C$ if the upper level sets $\lbrace x \in C : f(x) \ge c \rbrace$ are convex for every $c \in \mathbb{R}$. Then $f$ is quasiconcave on $C$ if and only if, for all $x, y \in C$,

$$f(y) \ge f(x) \implies \nabla f(x) \cdot (y - x) \ge 0.$$

## Remarks

Boyd and Vandenberghe state the equivalent condition for differentiable quasiconvex functions on an open convex domain, $f(y) \le f(x) \implies \nabla f(x) \cdot (y - x) \le 0$; applying it to $-f$ gives the form above.

## Proof sketch

(Only if.) If $f(y) \ge f(x)$, quasiconcavity gives $f\bigl(x + t (y - x)\bigr) \ge f(x)$ for $t \in [0, 1]$, so the derivative of $t \mapsto f\bigl(x + t (y - x)\bigr)$ at $t = 0$, which is $\nabla f(x) \cdot (y - x)$, is nonnegative.

(If.) Restrict to a segment: for $x, y \in C$ let $g(t) = f\bigl(x + t (y - x)\bigr)$ on $[0, 1]$ and $m = \min \lbrace g(0), g(1) \rbrace$. If $g(t_0) \lt m$ for some $t_0$, take the component $(a, b)$ of $\lbrace t : g(t) \lt m \rbrace$ containing $t_0$; then $g(a) = g(b) = m$. For $t \in (a, b)$ the hypothesis applied to the endpoints, where $g$ is larger, gives $g'(t)\,(0 - t) \ge 0$ and $g'(t)\,(1 - t) \ge 0$, so $g' = 0$ on $(a, b)$ and $g$ is constant on $[a, b]$, contradicting $g(t_0) \lt m$. Hence $g \ge m$ on $[0, 1]$, which is convexity of the upper level sets along every segment.

## Sources

- Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.4.3, first-order condition (3.20) (pp. 99–100, with differentiable functions defined on an open domain per Section 3.1.3).
