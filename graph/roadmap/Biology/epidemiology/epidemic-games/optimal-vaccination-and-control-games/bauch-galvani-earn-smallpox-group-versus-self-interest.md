# Bauch–Galvani–Earn group interest versus self-interest in smallpox vaccination

For voluntary pre-emptive smallpox vaccination with vaccine-associated mortality and emergency vaccination after an attack, the Nash equilibrium coverage chosen by self-interested individuals is always below the coverage that minimizes expected group mortality.

Let a population face a smallpox attack with probability $\pi_a\in(0,1]$, after which an SIR-type epidemic with $R_0>1$ unfolds and is contained by emergency vaccination, so the expected attack risk to an unvaccinated individual is a decreasing function $\Lambda(p)$ of the pre-emptive coverage $p\in[0,1]$. Pre-emptive vaccination carries death risk $r_v>0$ and smallpox carries death risk $r_s>r_v$. The individual payoff difference is $\Delta(p)=-r_v+\pi_ar_s\Lambda(p)$; the group objective is total expected deaths.

**Theorem (Bauch, Galvani and Earn, 2003).** Under the hypotheses above, the Nash equilibrium coverage $p_{\mathrm{ind}}$ (zero if $\Delta(0)\le 0$, else the root of $\Delta(p)=0$) and the group-optimal coverage $p_{\mathrm{grp}}$ satisfy

$$
p_{\mathrm{ind}}<p_{\mathrm{grp}}\quad\text{whenever }p_{\mathrm{grp}}>0,
$$

with explicit expressions for both as functions of $\pi_a$, $R_0$ and the death risks; self-interest therefore produces undervaccination relative to the group optimum.

## Depends on

None.

## Proof depends on

- [Payoff in the Bauch–Earn vaccination game](../adaptive-dynamics-of-vaccination-games/payoff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Smallpox model with pre-emptive and emergency vaccination and the attack-risk function.
2. Individual payoff, Nash equilibrium coverage and the group mortality objective.
3. Comparison of equilibrium and optimal coverage.

## Sources

- [C. T. Bauch, A. P. Galvani and D. J. D. Earn, *Group interest versus self-interest in smallpox vaccination policy*, Proceedings of the National Academy of Sciences USA 100 (2003), 10564-10567](https://doi.org/10.1073/pnas.1731324100)
