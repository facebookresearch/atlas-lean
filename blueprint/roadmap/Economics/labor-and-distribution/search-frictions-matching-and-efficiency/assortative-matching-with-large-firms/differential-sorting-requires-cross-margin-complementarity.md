
# Differential sorting requires cross-margin complementarity

In the [assignment economy with large firms](assignment-economy-with-large-firms.md), let $I$ be an open interval of worker types, let $\mu$ and $\theta$ be differentiable on $I$ with $\theta > 0$ and $\mu(I) \subset (0, \infty)$, and let $w$ be twice differentiable on $I$. Suppose that for every $x \in I$, the pair $(x, \theta(x))$ is a local maximizer of

$$(x', \theta') \mapsto f(x', \mu(x), \theta') - \theta' w(x'),$$

the problem of the firm of type $\mu(x)$ near its own choice. Then for every $x \in I$, at the point $(x, \mu(x), \theta(x), 1)$:

1. if $\mu'(x) > 0$, then $F_{12} F_{34} \ge F_{23} F_{14}$;
2. if $\mu'(x) < 0$, then $F_{12} F_{34} \le F_{23} F_{14}$.

## Depends on

- [Assignment economy with large firms](assignment-economy-with-large-firms.md)

## Proof depends on

- Mathlib (pinned), `IsLocalMax.hasDerivAt_eq_zero` in `Mathlib/Analysis/Calculus/LocalExtr/Basic.lean`: the derivative vanishes at a local maximum of a differentiable real function.
- Mathlib (pinned), `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` in `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: for the second-order condition.

Fix $x \in I$ and write $y = \mu(x)$, $\theta = \theta(x)$, and $\phi(x', \theta') = f(x', y, \theta') - \theta' w(x')$.

*First-order conditions.* Restricting $\phi$ to the two coordinate lines through $(x, \theta)$ gives one-variable local maxima, so

$$f_\theta(x, \mu(x), \theta(x)) = w(x), \qquad f_x(x, \mu(x), \theta(x)) = \theta(x)\, w'(x) \qquad (x \in I). \qquad (\ast)$$

*Second-order condition.* For a direction $v$, the function $g(t) = \phi((x, \theta) + t v)$ is twice differentiable with $g'(0) = 0$ and a local maximum at $0$. If $g''(0) > 0$, then $g'(t)/t \to g''(0)$ makes $g' > 0$ on some $(0, \varepsilon)$, so $g$ is strictly increasing on $[0, \varepsilon)$, contradicting the maximum. Hence $g''(0) = v^{\mathsf T} \mathbf H v \le 0$ for the Hessian

$$\mathbf H = \begin{pmatrix} f_{\theta\theta} & f_{x\theta} - w' \\ f_{x\theta} - w' & f_{xx} - \theta w'' \end{pmatrix}.$$

So $\mathbf H$ is negative semidefinite and $\det \mathbf H \ge 0$.

*Differentiating the first-order conditions.* Both identities $(\ast)$ hold on $I$; differentiating them in $x$ gives

$$f_{x\theta} - w' = -\mu' f_{y\theta} - \theta' f_{\theta\theta}, \qquad f_{xx} - \theta w'' = -\mu' f_{xy} - \theta' (f_{x\theta} - w').$$

Substituting the second into $\det \mathbf H \ge 0$, then the first, then $w' = f_x/\theta$ from $(\ast)$:

$$-\mu'(x)\, B \ge 0, \qquad B = f_{\theta\theta} f_{xy} - f_{y\theta} f_{x\theta} + \frac{f_{y\theta} f_x}{\theta}.$$

*Translation to $F$.* From $F(x, y, l, r) = r f(x, y, l/r)$, at $(x, y, \theta, 1)$:

- $F_1 = f_x$, $F_{12} = f_{xy}$, $F_{13} = f_{x\theta}$, $F_{23} = f_{y\theta}$ and $F_{33} = f_{\theta\theta}$;
- $F_{14} = f_x - \theta f_{x\theta}$ and $F_{34} = -\theta f_{\theta\theta}$.

Hence $\theta B = -F_{34} F_{12} + F_{23} F_{14}$. If $\mu'(x) > 0$, then $B \le 0$, which is part 1. If $\mu'(x) < 0$, then $B \ge 0$, which is part 2.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450> (version read: the authors' accepted manuscript in the University of Edinburgh repository; its numbering may differ from the journal article): Section 3.1, the first-order conditions (5) and (6), the second-order condition (7), the differentiated conditions (8) and (9), the substitutions leading to (10), and the translation (11)–(12). The source states the Hessian condition as negative definiteness with the weak inequality (7); this page uses the necessary condition, negative semidefiniteness.
