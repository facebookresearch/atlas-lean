# Perfect communication rules out extrinsic fluctuations

Consider the economy of the [output–beliefs fixed point](existence-and-uniqueness-of-the-output-beliefs-fixed-point.md) in a period $t$, with its $f$, $\alpha \in (0, 1)$ and $\eta$. Islands $i \in [0, 1]$ are paired in matches by a
measure-preserving involution $i \mapsto m(i)$, island $i$ has productivity $A_i$, and $x_i = \log y_i$ is its equilibrium log output, satisfying the best-response
condition (8)

$$x_i = (1 - \alpha)f_i + \frac\alpha\eta\log\mathbb E_i\bigl[e^{\eta x_{m(i)}}\bigr],\qquad f_i = \kappa + \frac{\log A_i}{1 - \vartheta},\quad \kappa = \frac{\log(\theta^\vartheta K^{1-\theta})}{1 - \vartheta},$$

where $\mathbb E_i$ is island $i$'s expectation. Let $\log Y = \int x_i\,di$ and $\log B = \int\mathbb E_i[x_{m(i)}]\,di$, and suppose that the cross-sectional distribution of $\log A_i$ is $F_A$,
with mean $\bar a = \int\log A\,dF_A(A)$, whatever the extrinsic shock $\xi_t$.

**Definition 2 (perfect communication).** In every match, the two islands share the same belief about the pair of their output levels.

**Proposition 2.** Under perfect communication, $x_i + x_{m(i)} = f_i + f_{m(i)}$ in every match, and

$$\log Y = \log B = \kappa + \frac{\bar a}{1 - \vartheta},$$

which does not depend on $\xi_t$.

*Proof.*

- *Known outputs.* Island $i$ knows its own output, so its belief about the pair $(x_i, x_{m(i)})$ is degenerate in the first coordinate; the partner's belief is
    degenerate in the second. A common belief is degenerate in both, so each island knows its partner's output, and $\mathbb E_i[e^{\eta x_{m(i)}}] = e^{\eta x_{m(i)}}$.

- *A match.* Condition (8) then reads $x_i = (1 - \alpha)f_i + \alpha x_{m(i)}$, and likewise with $i$ and $m(i)$ exchanged. Adding the two and dividing by $1 - \alpha > 0$ gives
    $x_i + x_{m(i)} = f_i + f_{m(i)}$.

- *Aggregation.* Since $m$ is a measure-preserving involution,

    $$2\log Y = \int\bigl(x_i + x_{m(i)}\bigr)di = \int\bigl(f_i + f_{m(i)}\bigr)di = 2\int f_i\,di = 2\Bigl(\kappa + \frac{\bar a}{1 - \vartheta}\Bigr),$$

    and $\log B = \int x_{m(i)}\,di = \log Y$. $\square$

The source proves Proposition 2 in its Appendix A by these steps and uses it for the "only if" part of its Theorem 2; this page makes the matching, the
belief about the pair of outputs and the cross-sectional distribution of productivity explicit. The source's relaxation to opposite expected terms of
trade, its extension to aggregate productivity shocks, and the "if" part of Theorem 2 are not stated here.

## Depends on

- [Existence and uniqueness of the output–beliefs fixed point](existence-and-uniqueness-of-the-output-beliefs-fixed-point.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 4, Definition 2, Proposition 2 with equation (9) and footnote 12 (pp.749–750), and Appendix A, the proofs of Theorem 2 and Proposition 2 (p.769).
