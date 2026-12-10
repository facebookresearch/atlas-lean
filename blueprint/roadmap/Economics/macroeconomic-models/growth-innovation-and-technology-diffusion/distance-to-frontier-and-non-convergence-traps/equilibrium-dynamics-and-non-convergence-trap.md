# Equilibrium dynamics and the non-convergence trap

In the [economy with entrepreneurial selection and credit constraints](economy-with-entrepreneurial-selection-and-credit-constraints.md),
suppose Assumption 1 holds, $\delta \in (\delta_L, \delta_H)$, and the entrepreneurs' participation constraints are slack (as
the source shows when $\sigma < 1/(1+r)$ and $N$ is large). Let

$$a_r(\mu, \delta) = \frac{\bigl[(1-\mu)(1-\sigma) + \tfrac{1+r}{1+g}\mu\sigma\bigr]\eta - \tfrac{\kappa(1-\phi)}{\delta N}}{(1-\mu)\sigma\lambda\gamma} .$$

Then for each $a_{t-1}$ there is a unique static equilibrium, in which young entrepreneurs run small projects, old
high-skill entrepreneurs are retained and run large projects, and old low-skill entrepreneurs are retained (and run large
projects) when $a_{t-1} \le a_r(\mu, \delta)$ (taking the source's tie-break at $a_r(\mu, \delta)$) and terminated when $a_{t-1} > a_r(\mu, \delta)$; the threshold is increasing in $\delta$.
Proximity to the frontier therefore evolves as

$$a_t = \begin{cases} \dfrac{1+\sigma}{2(1+g)}\,(\eta + \lambda\gamma a_{t-1}) & \text{if } a_{t-1} \le a_r(\mu, \delta),\\[2mm]
\dfrac{1}{2(1+g)}\bigl[(\lambda + \sigma + (1-\lambda)\sigma)\eta + (1 + \sigma + (1-\lambda)\sigma)\lambda\gamma a_{t-1}\bigr] & \text{if } a_{t-1} > a_r(\mu, \delta).\end{cases}$$

Suppose the frontier grows at

$$g = \tfrac12\bigl[(\lambda + \sigma + (1-\lambda)\sigma)\eta + (1 + \sigma + (1-\lambda)\sigma)\lambda\gamma\bigr] - 1 > 0$$

(the second
branch at $a = 1$) and $(1-\sigma)\eta/\sigma < \lambda\gamma$, and let

$$a_{\mathrm{trap}} = \frac{(1+\sigma)\eta}{2(1+g) - \lambda\gamma(1+\sigma)} .$$

Then, from an initial $a_0$:

1. if $a_0 \le a_r(\mu, \delta) < a_{\mathrm{trap}}$, the economy starts with the investment-based strategy, crosses $a_r(\mu, \delta)$ in finite time, switches to innovation
   and converges to the frontier $a = 1$;

2. if $a_0 \le a_r(\mu, \delta)$ and $a_{\mathrm{trap}} \le a_r(\mu, \delta)$, it remains in the investment-based branch and converges to $a_{\mathrm{trap}} < 1$, where convergence stops;
3. if $a_0 > a_r(\mu, \delta)$, it uses the innovation-based strategy and converges to the frontier.

## Depends on

- [Economy with entrepreneurial selection and credit constraints](economy-with-entrepreneurial-selection-and-credit-constraints.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, P. Aghion and F. Zilibotti, "Distance to frontier, selection, and economic growth", *Journal of the European Economic Association* 4(1):37–74, 2006, <https://doi.org/10.1162/jeea.2006.4.1.37>:
    - Section 4.2: Lemma 1, Assumption 1, equations (18)–(21) and Proposition 1;
    - Section 4.3: equations (23)–(27) and Proposition 2.
