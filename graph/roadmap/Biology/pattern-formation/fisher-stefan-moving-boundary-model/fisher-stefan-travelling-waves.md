# Invading and receding Fisher–Stefan travelling waves

**Model.** In nondimensional form, a population density $u(x,t)$ occupies $0 < x < L(t)$ and satisfies

$$\frac{\partial u}{\partial t} = \frac{\partial^2 u}{\partial x^2} + u(1-u),\qquad \frac{\partial u}{\partial x}(0,t) = 0,\qquad u(L(t),t) = 0,$$

with the moving edge governed by the one-phase Stefan condition

$$\frac{dL}{dt} = -\kappa\,\frac{\partial u}{\partial x}(L(t),t),$$

where $\kappa \in \mathbb R$ is the single parameter.

**Travelling-wave problem.** A travelling wave on the half-line is a profile $U(z)$, $z = x - ct$, with the front at $z = 0$ and the left boundary sent to $z = -\infty$, solving

$$U'' + cU' + U(1-U) = 0\quad(-\infty < z < 0),\qquad U(-\infty) = 1,\quad U(0) = 0,\quad c = -\kappa\,U'(0).$$

Precisely, $U, V : \mathbb R \to \mathbb R$ form a [Fisher–Stefan wave](is-fisher-stefan-wave.md) of speed $c$ with Stefan parameter $\kappa$ when $U' = V$ and $V' = -cV - U(1-U)$ at every $z < 0$, with $0 < U(z) < 1$ and $V(z) < 0$ there, $(U(z), V(z)) \to (1, 0)$ as $z \to -\infty$, $U(0) = 0$, $V(0) < 0$ is the left derivative of $U$ at $0$, $V$ is continuous from the left at $0$, and $c = -\kappa V(0)$; their values for $z > 0$ are unrestricted.

**Properties.** For each real speed $c$:

1. there exist a real $\kappa$ and a Fisher–Stefan wave of speed $c$ with Stefan parameter $\kappa$ if and only if $c < 2$: waves exist at every invading speed $0 < c < 2$, at every receding speed $c < 0$ and at $c = 0$, and at no speed $c \ge 2$;
2. every Fisher–Stefan wave of speed $c$ with Stefan parameter $\kappa$ has $\kappa = -c/V(0)$, and, since $V(0) < 0$, it invades ($c > 0$) iff $\kappa > 0$, recedes ($c < 0$) iff $\kappa < 0$, and is stationary ($c = 0$) iff $\kappa = 0$.

## Sources

- M. El-Hachem, S. W. McCue and M. J. Simpson, "Invading and receding sharp-fronted travelling waves", Bulletin of Mathematical Biology (2021), <https://doi.org/10.1007/s11538-021-00862-y>. Numbering as in the preprint arXiv:2008.00662v3 (<https://arxiv.org/abs/2008.00662>): Sections 2–2.1, Equations (1)–(7); Sections 3.1–3.2, Equations (8)–(12), Figures 3–4; Appendix B.
