# Daley–Green waiting for news in the market for lemons

In dynamic lemons trading with gradually arriving public news, the equilibrium satisfying a belief refinement is unique: high-quality sellers delay as a signal, while low-quality sellers mix between waiting and selling at the low price.

**Setting.** A seller owns an asset of quality $\theta\in\{L,H\}$ with reservation values $k_L<k_H$ and buyer values $V_L<V_H$, $k_\theta<V_\theta$, and $V_L<k_H$. Competitive buyers make offers in continuous time; public news follows $dX_t=\mu_\theta\,dt+\sigma\,dB_t$ with $\mu_H>\mu_L$ and $\sigma>0$. All discount at rate $r>0$. The state is the public belief $\pi_t$ that $\theta=H$.

**Theorem (Daley and Green 2012).** There is a unique equilibrium satisfying their belief refinement. It is described by thresholds $0<\alpha<\beta<1$:

1. for $\pi_t\ge\beta$ buyers offer $\pi_tV_H+(1-\pi_t)V_L$ and both types sell;
2. for $\pi_t\in(\alpha,\beta)$ there is no trade and the seller waits for news;
3. at $\pi_t=\alpha$ the low type sells at $V_L$ at a rate that keeps the belief from falling below $\alpha$, while the high type never sells below $\beta$.

## Expansion

- Reduce equilibrium to value functions of the belief, which evolves by Bayes' rule from the news and from the low type's selling.
- Derive the free-boundary problem with value matching and smooth pasting at $\alpha$ and $\beta$.
- Use the refinement to pin down off-path beliefs about offers and prove uniqueness of the thresholds.

## Depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Proof depends on

None.

## Sources

- [Daley and Green, Waiting for News in the Market for Lemons, working-paper version (2011)](https://doi.org/10.2139/ssrn.1830234); published in Econometrica 80 (2012).
