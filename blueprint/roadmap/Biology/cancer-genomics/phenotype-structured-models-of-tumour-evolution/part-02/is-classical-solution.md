# Classical solution of the Fokker–Planck equation

For a daughter-trait density $G$ and a
death rate $m$, a path $t \mapsto f_t \in E$ is a classical solution of
$\frac{d}{dt} f_t = \bar L f_t$ on $[0, \infty)$ when there is $f' : \mathbb R \to E$,
continuous on $[0, \infty)$, such that for every $t \ge 0$, $f'_t$ is the derivative of $f$ at
$t$ within $[0, \infty)$ (one-sided at $t = 0$) and $(f_t, f'_t)$ lies in the closure of the
graph of $L$ on $D(A)$ (`generatorGraph`); when that closure is the graph of the closure
$\bar L$, this says that $f_t$ lies in the domain of $\bar L$ and $f'_t = \bar L f_t$. The
initial condition $f_0$ is imposed separately.

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4 (before Theorem 3.3), <https://arxiv.org/abs/2003.09342>.
