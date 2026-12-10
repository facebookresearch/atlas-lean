# Two-period cycles of the debt limit

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), with the dynamical system
$\phi_{t-1} = f(\phi_t)$ for the debt limit:

1. If $U^1_x(0, 0)h'(0) + U^1_y(0, 0) > \lambda(1 - \beta)/(\beta\pi)$, there is at least one positive steady state
   $\phi_s = f(\phi_s) > 0$; if moreover $f(y^*) < y^*$, the repayment constraint binds at every steady state.

2. Under the condition of part 1, suppose the positive steady state $\phi_s$ is unique and let $\tilde\phi$ maximize $f$ on $[0, \phi_s]$. From every initial
   $0 < \phi_0 < \tilde\phi$ there is a nonstationary equilibrium, possibly more than one, with $\phi_t \to 0$.

3. Suppose the positive steady state $\phi_s$ is unique and $f$ is differentiable at $\phi_s$. If $f'(\phi_s) < -1$, there is a two-period cycle, an equilibrium
   alternating between debt limits $\phi_1 < \phi_s < \phi_2$.

4. In any $n$-period cycle ($n \ge 2$ periodic points, not all equal), the repayment constraint binds at at least one periodic point: $\phi_t < y^*$ there.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Section III: Propositions 1–4 (proofs in Appendix A).
