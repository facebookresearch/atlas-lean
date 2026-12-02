# The footloose-capital vertical-linkages model in the natural state space

In the [footloose-capital model with vertical linkages](footloose-capital-vertical-linkages-model.md):

**Theorem.**

1. Every instantaneous equilibrium has $\bar w = \lambda w_1 + (1 - \lambda)w_2 = 1$ and $E_1 + E_2 = \sigma$.
2. For $\lambda \in (0, 1)$, the natural variables of an instantaneous equilibrium satisfy $\phi < \Delta < 1/\phi$ and the natural system (26) of [the natural state space](natural-state-space.md) with parameters $(\phi, x_{VL}, \theta_{VL})$, where $x_{VL} \in (0, 1)$ and $\theta_{VL} = \alpha \in (0, 1)$.
3. Consequently, at any instantaneous equilibrium with $\lambda \in (0, 1)$, $w_1 - w_2$ has the sign of $Q(s(\eta))$, with $Q$ and $s$ from [the closed form of the natural system](closed-form-of-the-natural-system.md) for these parameters. The mobile-expenditure ratios $\eta$ of interior steady states lie in a set of at most three elements.

**Proof.** (1) Multiply the two wage equations by $\lambda$ and $1 - \lambda$ and add. By the price-index equations the coefficients of $E_1/D_1$ and $E_2/D_2$ are $D_1$ and $D_2$, so $\sigma\bar w = E_1 + E_2 = \mu L_U + \mu\bar w + \alpha(\sigma - 1)\bar w$. With $\mu L_U = (1 - \alpha)\sigma + \alpha - \mu$, this reads $\bigl((1 - \alpha)\sigma + \alpha - \mu\bigr)(\bar w - 1) = 0$. The coefficient exceeds $(1 - \alpha) + \alpha - \mu > 0$, so $\bar w = 1$ and $E_1 + E_2 = \sigma$.

(2) By (1), $\lambda w_1 = \eta/(1 + \eta)$, $(1 - \lambda)w_2 = 1/(1 + \eta)$ and $\mu(L_U + 1) = \sigma - \alpha(\sigma - 1) > 0$, so $x_{VL} \in (0, 1)$.
- *First equation of (26).* Multiplying numerator and denominator of $E_1/E_2$ by $2(1 + \eta)$ gives $\bigl(\eta(\sigma + \alpha(\sigma - 1)) + \sigma - \alpha(\sigma - 1)\bigr)/\bigl(\sigma + \alpha(\sigma - 1) + \eta(\sigma - \alpha(\sigma - 1))\bigr) = (\eta + x_{VL})/(1 + \eta x_{VL})$.
- *Second equation.* The price-index equations give $D_1 - \phi D_2 = (1 - \phi^2)\lambda D_1^\alpha > 0$ and $D_2 - \phi D_1 = (1 - \phi^2)(1 - \lambda)D_2^\alpha > 0$. Hence $\phi < \Delta < 1/\phi$ and $(\Delta - \phi)/(1 - \phi\Delta) = \frac{\lambda}{1 - \lambda}\Delta^\alpha = (\eta/q)\Delta^\alpha$, which is the second equation with $\theta = \alpha$.
- *Third equation.* Dividing the wage equations and multiplying by $D_1/E_2$ gives $q = \Delta^\alpha(Y + \phi\Delta)/(\phi Y + \Delta)$.

(3) By (2) and the uniqueness in part 2 of [the natural state space](natural-state-space.md), $q = w_1/w_2$ equals the solution $q(\eta)$ of (26). By part 1 of the closed-form page, $\ln q(\eta) = Q(s(\eta))$. At an interior steady state $q = 1$, so $\eta \in \{\eta' > 0 : q(\eta') = 1\}$, which has at most three elements by part 3 of the closed-form page (with $0 < \theta_{VL} < 1$).

## Depends on

- [Footloose-capital model with vertical linkages](footloose-capital-vertical-linkages-model.md)
- [The natural state space of the core–periphery model](natural-state-space.md)

## Proof depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Appendix 2.1, pp. 233–234 ("By our choice of $L_U$, we have $\bar w = 1$ and $E_1 + E_2 = \sigma$ for all $\lambda$"; "it is easy to see that (61) reduces to (26) or (35), hence the FCVL model has the same dynamic properties as, and is isomorphic to, the FE and CP models"). **Disclosures:**
  - Parts 1–2 write out the reduction stated in the published text.
  - This page does not establish existence or uniqueness of the FCVL instantaneous equilibrium, or monotonicity of $\eta$ in $\lambda$. Accordingly "the same dynamic properties" (in particular a count of interior steady states in $\lambda$) is not stated here; part 3 bounds only the set of their mobile-expenditure ratios.

  Read in the published version.
