# Dynamic regret of online gradient descent in terms of comparator path length

Let $K$ be a subset of a real inner product space $E$ with $\|x - y\| \le D$ for all $x, y \in K$, and let $Q : E \to K$ satisfy $\|Q(y) - z\| \le \|y - z\|$ for every $y \in E$ and $z \in K$. For each round $t$, let the loss $f_t$ and the map $g_t$ satisfy $f_t(x) + \langle g_t(x), y - x\rangle \le f_t(y)$ and $\|g_t(x)\| \le G$ for all $x, y \in K$. Run [projected online gradient descent](../anytime-online-gradient-descent/ogd-iter-varying.md) from $x_0 \in K$, so that $x_{t+1} = Q\bigl(x_t - \eta_t g_t(x_t)\bigr)$. Fix $T \ge 1$ and a comparator sequence $(u_t)$ in $K$ whose path length $P_T = \sum_{0 \le t < T-1}\|u_{t+1} - u_t\|$ is at most $L$, and write $R_T = \sum_{t=0}^{T-1}\bigl(f_t(x_t) - f_t(u_t)\bigr)$ for the dynamic regret with the steps used. Then:

1. for a constant step $\eta > 0$,

    $$R_T \le \frac{D^2 + 2DL}{2\eta} + \frac{T\eta G^2}{2}, \qquad\text{hence}\qquad R_T \le \frac{7D^2}{4\eta} + \frac{LD}{\eta} + \frac{T\eta G^2}{2};$$

2. if $L \ge 1$, then for every $c > 0$ the step $\eta = c\sqrt{L/T}$ gives

    $$R_T \le \Bigl(\frac{D^2 + 2D}{2c} + \frac{cG^2}{2}\Bigr)\sqrt{TL},$$

    which one may apply with $L = P_T + 1$;
3. if $D, G > 0$: the constant step $\eta = D/(G\sqrt T)$ gives $R_T \le G(D + L)\sqrt T$; the constant step $\eta = \sqrt{D^2 + 2DL}/(G\sqrt T)$ gives $R_T \le G\sqrt{T(D^2 + 2DL)}$; and the varying steps $\eta_t = D/(G\sqrt{t+1})$ give $R_T \le \bigl(\tfrac32 D + L\bigr)G\sqrt T$.

## Sources

- Martin Zinkevich, "Online Convex Programming and Generalized Infinitesimal Gradient Ascent", Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003, Theorem 2, which gives the second inequality of item 1 for Euclidean projection onto a nonempty closed bounded convex set and differentiable convex costs; the first inequality of item 1 and the constants for the tuned steps are derived here.
- Elad Hazan, "Introduction to Online Convex Optimization", 2nd edition, MIT Press, 2022, Theorem 10.1.
