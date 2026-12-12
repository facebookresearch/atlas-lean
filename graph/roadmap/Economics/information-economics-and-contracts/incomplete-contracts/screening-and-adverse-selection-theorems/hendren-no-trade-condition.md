# Hendren no-trade condition for insurance markets

Private information about risk can make every insurance contract unprofitable: no allocation other than the endowment is implementable exactly when each type values insurance less than the average cost of the riskier types who would buy alongside it.

**Setting.** An agent with wealth $w$ faces a loss $\ell\in(0,w)$; type $\theta$ knows its loss probability $p(\theta)$, and $P=p(\theta)$ has distribution with support $\Psi\subseteq[0,1]$. All types share a strictly increasing, strictly concave, differentiable utility $u$. An allocation assigns consumption $(c_N(\theta),c_L(\theta))$ in the no-loss and loss states; it is implementable if it is incentive compatible, individually rational relative to the endowment $(w,w-\ell)$, and earns nonnegative expected profit for the insurer. **Theorem (Hendren 2013).** Up to changes on null types or in zero-probability loss outcomes, the endowment is the only implementable allocation if and only if, for every $p\in\Psi$ with $p<1$,

$$
p\,u'(w-\ell)\,\mathbb E[(1-P)\mathbf 1_{\{P\ge p\}}]\le (1-p)\,u'(w)\,\mathbb E[P\mathbf 1_{\{P\ge p\}}].
$$

When the upper tail has positive mass and its conditional mean is below one, this is the comparison of marginal willingness-to-pay odds with pooled loss odds.

## Expansion

- Show any implementable non-endowment allocation can be perturbed into a small contract offered to all types with $P\ge p$ for some $p$.
- Compare the marginal willingness to pay of type $p$ with the pooled price ratio of the adversely selected set.
- Conversely, when the inequality fails at some $p$, construct a profitable small contract.

## Depends on

- [Akerlof market for lemons unraveling](akerlof-lemons-unraveling.md)

## Proof depends on

- [Akerlof market for lemons unraveling](akerlof-lemons-unraveling.md)

## Sources

- [Hendren, Private Information and Insurance Rejections (working paper, 2012)](https://doi.org/10.3386/w18282)
