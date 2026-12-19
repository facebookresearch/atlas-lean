# Cabrales–Gossner–Serrano entropy and investor value

For investors who avoid ruin and trade no-arbitrage assets, one information structure is uniformly more valuable than another exactly when it reduces Shannon entropy about the state by more.

**Setting.** A finite state set with prior $p$. An investor with wealth $w>0$ and increasing utility in the ruin-averse class of Cabrales, Gossner and Serrano chooses how much of an asset to buy after observing a signal; assets are no-arbitrage, yielding nonpositive expected net return under the prior. An information structure $\alpha$ induces mutual information $I(\alpha)=H(p)-\mathbb E_\alpha H(q)$, with $H$ Shannon entropy and $q$ the posterior.

**Theorem (Cabrales, Gossner and Serrano 2013).** Use the paper's purchasing order: at the fixed prior, for every admissible investor, no-arbitrage investment problem and purchase price, whenever the investor rejects $\alpha$ at that price, the investor also rejects $\beta$ at that price. In the Cabrales–Gossner–Serrano investment model this ordering holds if and only if

$$
I(\alpha)\ge I(\beta).
$$

## Expansion

- For logarithmic utility with fair odds, the value of information equals the entropy reduction, giving the link to mutual information.
- Show that ruin aversion bounds each investor's gain relative to the logarithmic investor for small stakes, yielding a uniform comparison.
- Conversely construct an investor and asset for which a lower mutual information gives strictly lower value.

## Depends on

- [Posterior-separable information cost](posterior-separable-information-cost.md)

## Proof depends on

- [Posterior-separable information cost](posterior-separable-information-cost.md)

## Sources

- [Cabrales, A., Gossner, O. and Serrano, R. (2013). Entropy and the Value of Information for Investors. American Economic Review 103, 360–377](https://doi.org/10.1257/aer.103.1.360)
