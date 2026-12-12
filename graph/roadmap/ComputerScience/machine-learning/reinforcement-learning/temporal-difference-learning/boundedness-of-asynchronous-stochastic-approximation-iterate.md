# Boundedness of asynchronous stochastic-approximation iterates

On a filtered probability space, let $x(t)\in\mathbb R^n$ satisfy the coordinate updates $x_i(t+1)=x_i(t)+\alpha_i(t)(F_i((x_j(\tau^i_j(t)))_j)-x_i(t)+w_i(t))$. At each time $t$, $x(t)$, the steps and the read times are measurable with respect to the history at $t$, and $w_i(t)$ is measurable with respect to the history at $t+1$. The read times satisfy $0\le\tau^i_j(t)\le t$ and tend to infinity almost surely for each $i,j$. Almost surely, each coordinate has steps in $[0,1]$, divergent step sum, and every partial sum of squared steps is at most a deterministic $C$.

For each $i,t$, the positive and negative parts of $w_i(t)$ have equal conditional expectations given the history at $t$, and its conditional second moment is at most $A+B\max_{s\le t}\max_j|x_j(s)|^2$ almost surely, for deterministic $A,B\ge 0$. Suppose that $v_i>0$, $0\le\beta<1$ and $D\ge0$ satisfy $\|F(y)\|_v\le\beta\|y\|_v+D$ for every $y$, where $\|y\|_v=\max_i |y_i|/v_i$ (zero in dimension zero). Then, almost surely, there is a finite bound $K$, which may depend on the sample path, such that $|x_i(t)|\le K$ for every $t,i$.

## Sources

- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Assumptions 1–3 and 6 (pp. 188–189) and Theorem 1 (p. 189). <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
