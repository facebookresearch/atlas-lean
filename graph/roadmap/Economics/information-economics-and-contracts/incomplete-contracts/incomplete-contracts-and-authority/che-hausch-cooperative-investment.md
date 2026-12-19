# Che–Hausch cooperative investments and the value of contracting

When a seller's investment mainly benefits the buyer and the parties cannot commit not to renegotiate, no contract improves on the null contract, and investment stays below the first best.

**Setting.** Use the [hold-up model](holdup-investment-renegotiation-model.md) with one unit and a seller investment $e\ge0$ at cost $e$ that is purely cooperative: the buyer's value $v(e,\omega)$ is increasing and strictly concave in $e$, while the seller's cost $c(\omega)$ does not depend on $e$. The state is observed by both parties but unverifiable, trade is ex post efficient with positive probability, and renegotiation cannot be ruled out; the seller obtains share $1-\alpha\in(0,1)$ of renegotiation surplus. First-best $e^*$ maximizes $\mathbb{E}[\max(v-c,0)]-e$.

**Theorem (Che and Hausch 1999).** The null contract is optimal in the purely cooperative benchmark. Its investment $e^0$ maximizes $(1-\alpha)\mathbb E[(v(e,\omega)-c(\omega))^+]-e$. At a differentiable interior optimum the marginal condition is $(1-\alpha)\frac{d}{de}\mathbb E[(v(e,\omega)-c(\omega))^+]\big|_{e=e^0}=1$; at a differentiable zero optimum the right derivative of the objective is nonpositive. Strict underinvestment follows, for example, when expected gains from trade are differentiable and strictly concave and the first-best investment is positive and interior. More generally the null contract remains optimal whenever the cooperative component of investment is large enough relative to its selfish component.

## Expansion

- Show that renegotiation-proofness restricts the seller's payoff to a status-quo payoff plus a fixed share of the renegotiation gain.
- Any default trade transfers part of the investment return to the buyer, lowering the seller's marginal incentive.
- Hence the null default maximizes investment and welfare; strict concavity gives $e^0<e^*$.

## Depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)

## Proof depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)
- [Aghion–Dewatripont–Rey renegotiation design](aghion-dewatripont-rey-design.md)

## Sources

- [Che and Hausch (1999), Cooperative Investments and the Value of Contracting, American Economic Review 89, 125–147](https://doi.org/10.1257/aer.89.1.125)
