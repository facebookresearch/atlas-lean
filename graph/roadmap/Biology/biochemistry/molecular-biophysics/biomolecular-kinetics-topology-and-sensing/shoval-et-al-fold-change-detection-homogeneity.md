# Shoval-Goentoro-Hart-Mayo-Sontag-Alon theorem: a homogeneity symmetry of the dynamics implies fold-change detection

A sensory system with a stable steady state whose dynamics are unchanged when the input and its internal variables are scaled by the same factor responds identically to inputs differing by a constant factor, and returns exactly to its baseline output after a step.

Let $u(t)>0$ be a piecewise continuous input and consider $x'=f(x,y,u)$, $y'=g(x,y,u)$ with internal variables $x\in(0,\infty)^n$, outputs $y\in\mathbb R^m$ and $f,g$ locally Lipschitz in $(x,y)$, all solutions existing for $t\ge0$. Assume, as in the source, that for every constant input $u_0>0$ there is a unique steady state $(\bar x(u_0),\bar y(u_0))$ and that it is stable, attracting every solution with that constant input. The system has fold-change detection if for every input $u$ and every $p>0$, the output trajectory starting from the steady state for $u(0)$ under input $u$ coincides with the output trajectory starting from the steady state for $pu(0)$ under input $pu$; it shows exact adaptation if after any step of the input from $u_0$ to $u_1$, starting at the steady state for $u_0$, the output returns to $\bar y(u_0)$.

**Theorem (Shoval, Goentoro, Hart, Mayo, Sontag and Alon, 2010).** Under the hypotheses above, if $f$ and $g$ satisfy the homogeneity conditions displayed for all $p>0$ and all arguments, then the system has fold-change detection and exact adaptation:

$$
f(px,y,pu)=p\,f(x,y,u),\quad g(px,y,pu)=g(x,y,u)\ \implies\ y_{pu}(t)=y_u(t)\ (t\ge0),\quad \bar y(u_1)=\bar y(u_0)=\lim_{t\to\infty}y(t).
$$

If $(x,y)$ solves the system with input $u$, then $(px,y)$ solves it with input $pu$, and $(p\bar x(u_0),\bar y(u_0))$ is a steady state for $pu_0$, hence the steady state by uniqueness; uniqueness of solutions gives trajectory invariance, which needs no stability. Equality of steady-state outputs follows likewise, and the return to baseline after a step then follows from attraction of the post-step steady state. The stability premise cannot be dropped for that last part: $x'=x(x-u)/(x+u)$, $y'=x/(x+u)-y$ is homogeneous with unique steady state $(u,1/2)$, yet after a step from $u=1$ to $u=2$ the output tends to $0$. The incoherent feedforward loop $x'=u-x$, $y'=u/x-y$ satisfies all hypotheses.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Input-output systems, stable steady states, fold-change detection and exact adaptation.
2. Scaling symmetry of solutions under the homogeneity conditions and uniqueness of solutions.
3. Equality of steady-state outputs and return to baseline under the stability premise; the counterexample without stability.
4. The incoherent feedforward loop and biological realizations of the symmetry.

## Sources

- [O. Shoval, L. Goentoro, Y. Hart, A. Mayo, E. Sontag and U. Alon, *Fold-change detection and scalar symmetry of sensory input fields*, Proceedings of the National Academy of Sciences 107 (2010), 15995-16000.](https://doi.org/10.1073/pnas.1002352107)
