# Rational expectations solutions near perfect foresight

In the [nonlinear model with regimes and forcing processes](nonlinear-model-with-regimes-and-forcing-processes.md), suppose that the known perfect-foresight policy
function $g^*$ solves the perfect-foresight equation (12) and satisfies the bounds of that page with $A = A^{(0,0)} < \infty$ and $B = B^{(0,0)} < \infty$. Assume also,
as restrictions under which the source's argument is complete:

- *(L)* each equation is linear in its last argument, $f_{k,s,e}(x_0, x_1, x_2) = \tilde f_{k,s,e}(x_0, x_1) + Q_{k,s,e}x_2$, with $L(\tilde f_{k,s,e}) \le 1$ and $\lVert Q_{k,s,e}\rVert_2 \le 1$;
- *(D)* for every forcing process $\eta$ with $\lVert\eta\rVert_\infty \le \lambda$, each $g^{*(\eta)}_{k,s,e}$ maps $\mathcal D_{k,s}$ into $\mathcal D_{k,s+1}$;
- *(P)* the shock distribution $p$ has countable support, so that the integrals in (11) are sums.

**Theorem 3.** There exist $\gamma > 0$ and $\xi \in (0, 1)$ such that for all $\sigma, \delta \in [0, \xi)$ there is a policy function $g^{(\sigma,\delta)}$ that solves the model,
equation (11), satisfies the conditions of the linked page, and has

$$\lVert g^{(\sigma,\delta)} - g^*\rVert_\infty \le \gamma\max\{\sigma, \delta\} .$$

Here the conditions of the linked page are $\lVert g^{(\sigma,\delta)} - g^*\rVert_\infty \le \zeta$, $L(g^{(\sigma,\delta)}) < \infty$ and $A^{(\sigma,\delta)}, B^{(\sigma,\delta)} < \infty$.

*Proof.* We follow the source's Appendix H.6 and apply the [implicit function theorem by contraction](implicit-function-theorem-by-contraction.md).

- *Spaces.* Let $\mathcal V$ be the product over $(k, s, e)$ of the spaces of functions $\mathcal D_{k,s} \to \mathbb R^n$, with $\mathcal H = \{h : \lVert h\rVert_\infty < \infty\}$ and $\mathcal G = g^* + \mathcal H$, complete under the
    sup metric. Fix $c \in (0, C^{-1})$, put $\kappa = C(1 - cC)^{-1}$ and $\chi = (1 + \kappa c)D$, and fix $\hat\lambda \in (0, \min\{\lambda, \zeta/\kappa\}]$ and $\mu \in (0, \kappa^{-1})$. With $\hat\zeta = \kappa\hat\lambda$, let

    $$W = \{g \in \mathcal G : \lVert g - g^*\rVert_\infty \le \hat\zeta,\ L(g) \le \chi\},\qquad Y = \{h \in \mathcal H : \lVert h\rVert_\infty \le \hat\lambda,\ L(h) \le c\} .$$

    $Y$ is closed in $\mathcal H$. For $g \in W$ and $x \in \mathcal D_{k,s}$, $y = g_{k,s,e}(x)$ lies in $\mathcal D_{k,s+1} \cap \mathcal D_{l,1}$ by the $\zeta$-ball condition, and the source's (24)–(25) give

    $$\lVert g_{k,s+1,e}(y) - g_{k,s+1,0}(y)\rVert_2 \le A + 2\hat\zeta,\qquad \lVert g_{l,1,e}(y) - g_{k,s+1,e}(y)\rVert_2 \le B + 2\hat\zeta .$$

- *Forcing fixed point.* For $h \in Y$ and $x \in \mathcal D_{k,s}$, let $\Theta^{(h)}_{k,s,e}(x)$ send $\eta$ to the sequence of values of $h$ along the forced perfect-foresight path $\mathcal P^{(\eta)}_{k,s,e}(x)$.
    It maps the ball $\lVert\eta\rVert_\infty \le \hat\lambda$ into itself and is a $cC$-contraction, by the $C$-Lipschitz property of $\mathcal P$ in $\eta$. Its fixed point $\eta^{(h)}_{k,s,e}(x)$
    has $\eta^{(0)} = 0$, and the estimate

    $$\lVert\eta^{(h_1)} - \eta^{(h_2)}\rVert_\infty \le \lVert h_1 - h_2\rVert_\infty + cC\lVert\eta^{(h_1)} - \eta^{(h_2)}\rVert_\infty$$

    makes it $(1 - cC)^{-1}$-Lipschitz in $h$; likewise it is $cD(1 - cC)^{-1}$-Lipschitz in $x$. Let $\hat g^{*(h)}_{k,s,e}(x) = g^{*(\eta)}_{k,s,e}(x)$ with $\eta = \eta^{(h)}_{k,s,e}(x)$.
    Uniqueness of the fixed point at the next state gives the source's equation (26): $\hat g^{*(h)}$ satisfies the perfect-foresight equations forced by $h$.

- *The map F.* Hence $\hat g^*$ is $\kappa$-Lipschitz in $h$, with $\lVert\hat g^{*(h)} - g^*\rVert_\infty \le \hat\zeta$ and $L(\hat g^{*(h)}) \le \chi$, so $X = \hat g^*(Y) \subseteq W$. Let

    $$\Psi(g)_{k,s,e}(x) = f_{k,s,e}\bigl(x, g_{k,s,e}(x), g_{k,s+1,0}(g_{k,s,e}(x))\bigr) .$$

    By (L), $\Psi$ is $(2 + \chi)$-Lipschitz on $W$, with $\Psi(g^*) = 0$ and $\Psi(\hat g^{*(h)}) = h$. So $\Psi|_X$ is a bijection $X \to Y$ with inverse $\hat g^*$. As a bi-Lipschitz
    image of the complete space $Y$, $X$ is complete. Condition 1 of the lemma holds with $U = X$, $V = Y$ and $F = \Psi|_X$.

- *The perturbation.* Take the parameter space $[0, \bar\sigma] \times [0, \bar\delta]$ with the max metric, where $\bar\sigma, \bar\delta$ are the source's minima. Let $\Phi^{(\sigma,\delta)}$ be the
    right-hand side of (11), a zero of which solves the model, and $\Gamma^{(\sigma,\delta)} = \Phi^{(\sigma,\delta)} - \Psi$. By (L), $\Gamma^{(\sigma,\delta)}(g)$ collects the shock and transition
    terms multiplied by $Q$. The bounds above and the choice of $\bar\sigma, \bar\delta$ give $\Gamma^{(\sigma,\delta)}(X) \subseteq Y$: for $g \in X$,

    $$\lVert\Gamma^{(\sigma,\delta)}(g)\rVert_\infty \le \sigma(A + 2\hat\zeta) + \delta(B + 2\hat\zeta) \le \hat\lambda,$$

    $$L(\Gamma^{(\sigma,\delta)}(g)) \le 2\sigma\chi^2 + \delta[L_\Sigma(\omega)(B + 2\hat\zeta) + 2\chi^2] \le c .$$

    With $g = -\Gamma$ in the lemma, condition 2 holds with the constant $\mu$, since $2(\sigma + \delta)(1 + \chi) \le \mu$, and condition 3 holds with

    $$\nu = A + 2\hat\zeta + (1 + 2\bar\delta)(B + 2\hat\zeta) .$$

- *Conclusion.* Here $\kappa\mu < 1$, $\Phi^{(0,0)}(g^*) = 0$ and $\Psi(g^*) = 0$. For each $\gamma > \kappa\nu/(1 - \kappa\mu)$ the lemma gives $\xi$ such that for $\sigma, \delta < \xi$ some $g^{(\sigma,\delta)} \in X$
    has $\Phi^{(\sigma,\delta)}(g^{(\sigma,\delta)}) = 0$ and the stated bound. As $X \subseteq W$, the remaining conditions follow from the definition of $W$ and (24)–(25). $\square$

The source states Theorem 3 for general equations, reducing to (L) by scaling and an augmented system; here (L) is a hypothesis. So are (D),
which the source uses in composing the forced policy functions, and (P), under which the integrals over shocks are defined for every policy
function. The source's remarks on multiplicity of rational expectations solutions are not stated here. The proof is this page's own account of
the source's argument, with the completeness of $X$ argued from the bi-Lipschitz bijection and the Lipschitz dependence of the forcing fixed
point argued directly.

## Depends on

- [Nonlinear model with regimes and forcing processes](nonlinear-model-with-regimes-and-forcing-processes.md)

## Proof depends on

- [Implicit function theorem by contraction](implicit-function-theorem-by-contraction.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Appendix F, Theorem 3 (Restated) (appendix p.50), and Appendix H.6, Proof of Theorem 3 (appendix pp.71–82).
