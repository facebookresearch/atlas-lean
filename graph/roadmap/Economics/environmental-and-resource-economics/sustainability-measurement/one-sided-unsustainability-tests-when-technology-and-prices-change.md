# One-sided unsustainability tests when technology and prices change over time

Extend the economy of [one-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md) to production possibilities $\mathcal S(K, t)$ that depend directly on time, through technical progress or changing world prices. Following Pemberton and Ulph, treat time as a stock. Its augmented stocks are $K^\dagger = (K, t)$ and augmented investments $I^\dagger = (I, 1)$, and with a co-state $\Psi_t$ for time the augmented Hamiltonian along the optimal path is $H^{\dagger\ast} = U^\ast + \Psi\cdot I^\ast + \Psi_t$. The *value of time* is $Q_t = \Psi_t/(\lambda\pi)$. *Augmented net investment* is $Q^\dagger\cdot I^{\dagger\ast} = Q\cdot I^\ast + Q_t$, and *augmented green NNP* is $Y^\dagger = Y + Q_t$. Here, as before, $U^\ast = U(C^\ast)$, $Q = \Psi/(\lambda\pi)$ with $\lambda\pi > 0$, $Y = P\cdot C^\ast + Q\cdot I^\ast$, and $R$ is the real interest rate. The source states, from Asheim and Weitzman, the augmented relations

$$
\dot H^{\dagger\ast} = \rho\,(H^{\dagger\ast} - U^\ast) \quad (17), \qquad \dot Y^\dagger = R\,Q^\dagger\cdot I^{\dagger\ast} \quad (19),
$$

which are hypotheses here. Maximum sustainable utility $U^m(t)$ and sustainability at $t$ are defined as on the one-sided-tests page, from the stocks $K^\dagger(t)$.

**Theorem.** Assume (17) and (19) on $[t, \infty)$, that the optimal utility path from $t$ is unique and not constant, and that $H^{\dagger\ast}(s)e^{-\rho(s - t)} \to 0$ as $s \to \infty$. Let $W^\ast(t) = \int_t^\infty U^\ast(s)e^{-\rho(s - t)}\, ds$ be maximized welfare from $t$.

1. $H^{\dagger\ast}(t) = \rho\, W^\ast(t) > U^m(t)$.
2. If $Q(t)\cdot I^\ast(t) + Q_t(t) \le 0$, then $U^\ast(t) > U^m(t)$.
3. If $R(t) > 0$ and $\dot Y(t) + \dot Q_t(t) \le 0$, then $U^\ast(t) > U^m(t)$.
4. *(Augmented Hartwick rule.)* If (17) holds on $[t_0, \infty)$ and $Q\cdot I^\ast + Q_t = 0$ on $[t_0, \infty)$, then $U^\ast$ is constant on $[t_0, \infty)$.

**Proof.** *Part 1.* By (17),

$$
\frac{d}{ds}\big[-H^{\dagger\ast}(s)e^{-\rho(s - t)}\big] = \big(\rho H^{\dagger\ast}(s) - \dot H^{\dagger\ast}(s)\big)e^{-\rho(s - t)} = \rho\,U^\ast(s)e^{-\rho(s - t)}.
$$

Integrating over $[t, S]$ with the [integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) and letting $S \to \infty$ under the transversality condition gives $H^{\dagger\ast}(t) = \rho W^\ast(t)$. The constant path at utility $U^m(t)$ is feasible from $K^\dagger(t)$ and has present value $U^m(t)/\rho$. It differs from the unique, non-constant optimum, so $U^m(t)/\rho < W^\ast(t)$.

*Part 2.* Since $\lambda\pi > 0$, $\Psi\cdot I^\ast + \Psi_t \le 0$, so $H^{\dagger\ast}(t) \le U^\ast(t)$. By part 1, $U^\ast(t) \ge H^{\dagger\ast}(t) > U^m(t)$.

*Part 3.* $\dot Y^\dagger = \dot Y + \dot Q_t$, so (19) and $R(t) > 0$ give $Q^\dagger\cdot I^{\dagger\ast} \le 0$ at $t$. Apply part 2.

*Part 4.* On $[t_0, \infty)$, $\Psi\cdot I^\ast + \Psi_t = 0$, so $H^{\dagger\ast} = U^\ast$. Then $U^\ast$ is differentiable and

$$
\dot U^\ast = \dot H^{\dagger\ast} = \rho(H^{\dagger\ast} - U^\ast) = 0.
$$

By the [mean value theorem](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md), $U^\ast$ is constant there.

Parts 2 and 3 are the source's Proposition 4, (20) and (21), and part 4 is its augmented Hartwick rule (22). Part 3 assumes $R(t) > 0$, as the green-NNP test of Proposition 1 does; this hypothesis is not among the extra assumptions the source states for Proposition 4, whose proof is that of Proposition 1. With $\mathcal S$ independent of time, $\Psi_t = 0$, and part 4 reduces to the Hartwick result of the [Hartwick rule](hartwick-rule/hartwick-result-and-its-converse.md) page in its setting of competitive paths.

## Depends on

- [One-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 3, the augmented variables and relations (17)–(19), Proposition 4 (equations (20)–(21)) and the augmented Hartwick rule (22), printed pp. 620–621.
