# Ausubel partially revealing REE

Ausubel constructed competitive exchange economies, without noise traders and without the CARA-normal structure, whose rational expectations equilibria are partially revealing: prices carry a nontrivial aggregate of private information but not the information itself.

**Setting.** Finitely many traders trade $L\ge 2$ commodities; prices lie in $\Delta^\circ$, of dimension $L-1$. Traders receive private signals whose joint value $s$ ranges over a set of dimension $m>L-1$. Utilities are smooth, strictly increasing, strictly concave and state dependent, endowments are strictly positive, and noise is degenerate. The class of economies is specified in the source so that the dependence of full-communication demands on $s$ factors through lower-dimensional statistics.

**Theorem (Ausubel 1990).** Every economy in this class has a rational expectations price function $\phi$, in the sense of the companion definition with degenerate noise, such that

$$
\{\varnothing,\Omega\}\subsetneq\sigma(\phi(s))\subsetneq\sigma(s)\quad\text{modulo null sets},
$$

so the price alone is informative but does not recover the pooled signals. For partial revelation in the companion definition's stronger sense, verify in the construction that $\sigma(s)\not\subseteq\sigma(s_i,\phi(s))$ modulo null sets for at least one trader $i$.

**Remarks.** Under the dimension inequality $m>L-1$ fully revealing equilibria are not available generically, and the example shows that partial revelation is compatible with genuinely competitive, noise-free trading.

## Expansion

- Choose preferences and signal structure so that each trader's conditional expected utility given her signal and a candidate price statistic has a closed form.
- Identify a statistic of the pooled signals such that market clearing with conditioning on that statistic determines a price that is a strictly monotone function of the statistic.
- Verify the fixed point: given the price, each trader's optimal demand clears markets for every signal profile.
- Show the statistic is a nonconstant, non-injective function of $s$, giving partial revelation.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Ausubel, L. M. (1990). [Partially-revealing rational expectations equilibrium in a competitive economy, *Journal of Economic Theory* 50, 93-126](https://doi.org/10.1016/0022-0531(90)90087-z).
