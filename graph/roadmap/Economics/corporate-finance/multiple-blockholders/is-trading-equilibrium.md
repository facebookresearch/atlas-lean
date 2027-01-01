# Trading equilibrium of the multiple-blockholder model

In the Edmans–Manso model with
$I$ blockholders, let $\hat a \ge 0$ and $\hat b_1, \dots, \hat b_I \ge 0$ be the conjectures of
the market maker and the blockholders about the first-stage actions, and let
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$ be
independent. Blockholder $i$ orders $x_i(v)$ when firm value is $v$, and the market maker sets
the price $P(y)$ when the order flow is $y$. The profile $(x, P)$ is a trading equilibrium for
these conjectures when

* every $x_i$ and $P$ is measurable;
* for every blockholder $i$, every firm value $v$ and every order $q$,

    $$E\Bigl[q \bigl(v - P(q + \textstyle\sum_{j \ne i} x_j(v) + \tilde\varepsilon)\bigr)\Bigr]
    \le E\Bigl[x_i(v) \bigl(v - P(\textstyle\sum_j x_j(v) + \tilde\varepsilon)\bigr)\Bigr];$$

* with firm value $\tilde v = \varphi_a \log(1 + \hat a) + \varphi_b \log(1 + \sum_i \hat b_i) + \tilde\eta$
  and order flow $\tilde y = \sum_i x_i(\tilde v) + \tilde\varepsilon$, the price
  $P(\tilde y)$ equals $E[\tilde v \mid \tilde y]$ almost surely.

An expectation that does not exist is read as $0$. Edmans and Manso state the conditions for a
linear pricing rule: each blockholder maximizes $E[(\tilde v - \tilde p) x_i \mid \tilde v = v]$,
and the market maker sets $\tilde p = E[\tilde v \mid \tilde y]$.

## Sources

- A. Edmans and G. Manso, [Governance Through Trading and Intervention: A Theory of Multiple Blockholders](https://alexedmans.com/wp-content/uploads/2024/06/MB.pdf), *The Review of Financial Studies* 24(7), 2011, 2395–2428, §2, (1), and §2.1, Proposition 1.
- [Authors' manuscript with online appendix](https://faculty.haas.berkeley.edu/manso/mb.pdf), §2.1 and Appendix A, proof of Proposition 1, pp. 32–33, especially (40)–(42). The definition here allows measurable strategies and uses almost-sure equality under the conjectured law.
