# Price informativeness in the multiple-blockholder model

In the Edmans–Manso model, let
the blockholders order $x_i(v)$ when firm value is $v$ and the market maker set the price $P(y)$
when the order flow is $y$, and let the actions be $a \ge 0$ and $b_1, \dots, b_I \ge 0$, with
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$
independent and firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_i b_i) + \tilde\eta$. Price
informativeness is

$$E\left[\frac{d\tilde p}{d\tilde v}\right]
  = E\left[\frac{d}{dv} P\Bigl(\sum_i x_i(v) + \tilde\varepsilon\Bigr)\Big|_{v = \tilde v}\right],$$

with the derivative read as $0$ where it does not exist and the expectation read as $0$ when it
does not exist.

Edmans and Manso define price informativeness as $E[d\tilde p / d\tilde v]$.

## Sources

- A. Edmans and G. Manso, [Governance Through Trading and Intervention: A Theory of Multiple Blockholders](https://alexedmans.com/wp-content/uploads/2024/06/MB.pdf), *The Review of Financial Studies* 24(7), 2011, 2395–2428, §2, (1), and §2.1, p. 2406, before Proposition 2.
- [Authors' manuscript with online appendix](https://faculty.haas.berkeley.edu/manso/mb.pdf), §2.1, p. 10. Reading undefined derivatives and expectations as zero is a convention of this definition.
