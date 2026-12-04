# Geometric bounds on news responses

In the [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md), assume
Assumptions 1–3, with $F$ as in Assumption 1, and put

$$G = -C(B + CF)^{-1} .$$

For $k \ge 1$, let $x^{(k)}$ be the solution of the problem with news for $x_0 = \mu$ and a unit forcing term in period $k$ only, with any horizon $T \ge k$. Then:

1. *News responses.* For all $t, k \ge 1$,

    $$x^{(k)}_t - \mu = -\sum_{j=1}^{\min\{t,k\}}F^{t-j}(B + CF)^{-1}G^{k-j}I_{\cdot,1},$$

    and $M_{t,k} = x^{(k)}_{1,t} - \mu_1$ is the first entry of this vector whenever $t, k \le T$.

2. *Geometric bounds.* Suppose that the spectral radius of $G$ is below $1$. Let $\phi_F, \phi_G \in (0, 1)$ and constants $\mathcal C_F, \mathcal C_G$ satisfy
    $\lVert F^n\rVert_2 \le \mathcal C_F\phi_F^n$ and $\lVert G^n\rVert_2 \le \mathcal C_G\phi_G^n$ for all $n \ge 0$, and let $\mathcal D = \mathcal C_F\mathcal C_G\lVert(B + CF)^{-1}\rVert_2$. Then for all $t, k \ge 1$,

    $$\lVert x^{(k)}_t - \mu\rVert_2 \le \mathcal D\sum_{j=1}^{\min\{t,k\}}\phi_F^{t-j}\phi_G^{k-j} = \mathcal D\phi_F^t\phi_G^k\frac{(\phi_F\phi_G)^{-\min\{t,k\}} - 1}{1 - \phi_F\phi_G},$$

    and in particular $|M_{t,k}|$ obeys the same bound.

Such constants exist for every $\phi_F$ above the spectral radius of $F$ and every $\phi_G$ above that of $G$, since then $(F/\phi_F)^n \to 0$ and $(G/\phi_G)^n \to 0$.

*Proof.*

- *Part 1.* By the recursion of [uniqueness in purely forward-looking models](uniqueness-in-purely-forward-looking-models.md), step (a), from the source's
    Appendix D.2, $x_t - \mu = s_t + F(x_{t-1} - \mu)$ with $s_{T+1} = 0$ and $s_t = -(B + CF)^{-1}(Cs_{t+1} + I_{\cdot,1}y_t)$. Since $(B + CF)^{-1}C(B + CF)^{-1} = -(B + CF)^{-1}G$,
    induction downward from $t = T$ gives

    $$s_t = -(B + CF)^{-1}\sum_{j\ge0}G^jI_{\cdot,1}y_{t+j},$$

    so for the unit forcing term in period $k$, $s_t = -(B + CF)^{-1}G^{k-t}I_{\cdot,1}$ for $t \le k$ and $s_t = 0$ for $t > k$. With $x_0 = \mu$,
    $x_t - \mu = \sum_{j=1}^tF^{t-j}s_j$, which is the formula. The first entry is $M_{t,k}$ by its definition, the source's equation (6).

- *Part 2.* Bound the $j$-th term by

    $$\lVert F^{t-j}\rVert_2\lVert(B + CF)^{-1}\rVert_2\lVert G^{k-j}\rVert_2 \le \mathcal D\phi_F^{t-j}\phi_G^{k-j}$$

    and sum the geometric series in $(\phi_F\phi_G)^{-1}$. The first entry is bounded by the Euclidean norm. $\square$

The source derives part 1 and the bound of part 2 in its online Appendix H.4, within the proof of its Proposition 2, with the spectral radius of
$G$ below $1$ obtained there from Assumptions 1–2; here that is a hypothesis. The source's further bounds on the limits of the diagonals of $M$ and
on the existence constant of its Proposition 2 are not stated here. The proof is this page's own.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)

## Proof depends on

- [Uniqueness in purely forward-looking models](uniqueness-in-purely-forward-looking-models.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Appendix D.2 (appendix p.20) and Appendix H.4 (appendix pp.64–67).
