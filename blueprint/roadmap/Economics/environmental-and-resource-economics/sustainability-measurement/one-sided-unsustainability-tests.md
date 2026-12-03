# One-sided unsustainability tests from net investment and green NNP

Consider a deterministic, continuous-time, representative-agent economy with constant population and autonomous production. At time $t \ge 0$ a vector $C(t)$ of consumption goods, environmental amenities included, gives utility $U(C(t))$, where $U$ is concave, nondecreasing and twice continuously differentiable. A vector $K(t)$ of productive stocks (natural resources, built, human, knowledge and foreign capital) evolves by net investment $I(t) = \dot K(t)$, and $(C(t), I(t))$ must lie in a smooth convex production possibilities set $\mathcal{S}(K(t))$, with $K(0) = K_0$ given. The economy follows the path $(C^\ast, I^\ast)$ that maximizes $\int_0^\infty U(C(t)) e^{-\rho t}\, dt$ for a constant utility discount rate $\rho > 0$.

Along it, with shadow investment prices $\Psi(t)$, the current-value Hamiltonian $H^\ast(t) = U(C^\ast(t)) + \Psi(t) \cdot I^\ast(t)$ satisfies $\dot H^\ast(t) = \rho\, \Psi(t) \cdot I^\ast(t)$. Real prices are $P(t) = \nabla U(C^\ast(t))/(\lambda(t)\pi(t))$ and $Q(t) = \Psi(t)/(\lambda(t)\pi(t))$, where $\lambda(t) > 0$ is the marginal utility of current expenditure and the price index $\pi(t) > 0$ satisfies the Divisia condition $\dot P(t) \cdot C^\ast(t) = 0$; the real interest rate is $R(t) = \rho - \dot\lambda(t)/\lambda(t) - \dot\pi(t)/\pi(t)$. *Net investment* is $Q(t) \cdot I^\ast(t)$ and *green net national product* is $Y(t) = P(t) \cdot C^\ast(t) + Q(t) \cdot I^\ast(t)$; then $\dot Y(t) = R(t)\, Q(t) \cdot I^\ast(t)$.

The *maximum sustainable utility* at $t$ is

$$
U^m(t) = \max \{ \bar U : U(C(s)) \ge \bar U \text{ for all } s \ge t \text{ on some feasible path from } K(t) \},
$$

and the economy is *sustainable at $t$* if $U(C^\ast(t)) \le U^m(t)$.

**Theorem.** Assume that the optimal utility path is unique and not constant, that $R(t) > 0$, and that the transversality condition $H^\ast(s) e^{-\rho(s - t)} \to 0$ as $s \to \infty$ holds. If $Q(t) \cdot I^\ast(t) \le 0$, or if $\dot Y(t) \le 0$, then the economy is unsustainable at $t$: $U(C^\ast(t)) > U^m(t)$.

The source imposes the first two conditions as one joint assumption and works with the relation $H^\ast(t)/\rho = \int_t^\infty U(C^\ast(s))e^{-\rho(s-t)}\,ds$ from Asheim and Weitzman, which rests on the transversality condition; here that condition is stated as a hypothesis. Its proof uses $R(t) > 0$ only for the green NNP test, so the net investment test holds without it; this is a reading of the proof, not a separately stated result.

**Proof.** Nonpositive net investment gives $\Psi(t) \cdot I^\ast(t) \le 0$, so $H^\ast(t) \le U(C^\ast(t))$. Integrating

$$
\frac{d}{ds}\big[-H^\ast(s)e^{-\rho(s-t)}\big] = \rho\, U(C^\ast(s)) e^{-\rho(s-t)}
$$

shows $H^\ast(t)/\rho = \int_t^\infty U(C^\ast(s))e^{-\rho(s-t)}\, ds$, the maximized welfare from $t$. A constant path at utility $U^m(t)$ is feasible, so uniqueness and non-constancy of the optimum give $H^\ast(t) > U^m(t)$, and hence $U(C^\ast(t)) \ge H^\ast(t) > U^m(t)$. When $R(t) > 0$, $\dot Y(t) \le 0$ forces $Q(t) \cdot I^\ast(t) \le 0$.

The tests are one-sided: positive net investment or rising green NNP does not imply sustainability.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; published version hosted by the author: Section 2.1 (the economy, problem (1), Hamiltonian (2) and relation (3), prices (4)–(6), green NNP (7) and relation (8), from Asheim and Weitzman), Section 2.2 (definitions (9)–(10), Proposition 1 with its extra assumption, result (11) and proof (12)–(14), and the first comment on one-sidedness).
- G. B. Asheim and M. L. Weitzman, "Does NNP growth indicate welfare improvement?", *Economics Letters* 73:233–239, 2001 (the economy and the relation $\dot Y = R\, Q \cdot I^\ast$).
