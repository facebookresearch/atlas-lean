# State-dependent Phillips curve

In the [island economy with Ss price setting](island-economy-with-ss-price-setting.md), let lowercase letters denote log deviations from the steady state,
with $q^*_t$ the average reset price net of the idiosyncratic productivity terms, $p_t$ the log price index, $w_t$ the economy-wide wage and $w_{z,t}$ the wage on
an island whose firms reset at $t$. Take the source's log-linear relations as given: the reset price and the island wage relation of its Appendix B,

$$q^*_t = (1 - \beta\alpha)E_t\sum_{i\ge0}(\beta\alpha)^iw_{z,t+i},\qquad w_{z,t+i} = w_{t+i} - \varphi\varepsilon(q^*_t - p_{t+i}),$$

the latter its equation (B3), and its price index (28), read as $\pi_t = (1 - \alpha)(q^*_t - p_{t-1})$, that is, $p_t = (1 - \alpha)q^*_t + \alpha p_{t-1}$. Assume the sequences
are bounded, $\alpha, \beta \in (0, 1)$, $\varphi \ge 0$ and $\varepsilon > 1$. Let $\Psi = 1/(1 + \varphi\varepsilon)$ and $\pi_t = p_t - p_{t-1}$. Then:

1. *Reset price* (equation (B4)).

    $$q^*_t = (1 - \beta\alpha)[\Psi(w_t - p_t) + p_t] + \beta\alpha E_tq^*_{t+1} .$$

2. *Phillips curve* (equations (B5), (29)–(30)). $\pi_t = \lambda(w_t - p_t) + \beta E_t\pi_{t+1}$, where

    $$\lambda = \frac{(1 - \alpha)(1 - \beta\alpha)}{\alpha}\Psi .$$

3. *Output form* (equations (B6)–(B7)). If also $w_t - p_t = \kappa\hat Y_t$ with $\kappa = 1 + \varphi$ (equation (B6) in deviations), then
    $\pi_t = \lambda\kappa\hat Y_t + \beta E_t\pi_{t+1}$.

The source states parts 1–3 in its Appendix B and Section V.B, with the price index (28) read as above. Its remark that with aggregate productivity shocks $\hat Y$ would be replaced by the output gap is not stated here.

## Depends on

- [Island economy with Ss price setting](island-economy-with-ss-price-setting.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Sources

- M. Gertler and J. Leahy, "A Phillips curve with an Ss foundation", *Journal of Political Economy* 116(3):533–572, 2008, <https://doi.org/10.1086/589522>, Section V.A–B, equations (28)–(30) (p.552), and Appendix B, equations (B1)–(B7) (pp.564–565).
