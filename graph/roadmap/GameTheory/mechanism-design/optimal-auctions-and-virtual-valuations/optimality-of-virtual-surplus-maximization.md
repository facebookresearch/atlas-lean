# Virtual surplus maximization is revenue optimal

Consider $n \ge 1$ bidders in the [regular single-parameter auction model](regular-auction-model.md).
Let $X \subseteq \mathbb{R}_{\ge 0}^n$ be the feasible set, with $0 \in X$, and let $\phi_i$ be
bidder $i$'s nondecreasing virtual valuation on $[a_i,b_i]$. Suppose a measurable allocation
rule $x$ attains the maximum at every report profile $s$:

$$
x(s) \in \arg\max_{y\in X} \sum_{i=1}^n \phi_i(s_i)y_i.
$$

Assume the model's tie condition on flat portions of each virtual valuation. If every virtual
value is negative, the rule allocates nothing. The claim does not assert existence or
uniqueness of a maximizing rule.

Charge bidder $i$ the Myerson payment with zero utility at the lowest value, holding the
other reports $s_{-i}$ fixed:

$$
p_i(s) = s_i x_i(s) - \int_{a_i}^{s_i} x_i(t,s_{-i})\,dt.
$$

Then $(x,p)$ is dominant-strategy incentive compatible and individually rational. For every
other feasible mechanism $(y,q)$ with these two properties in the same model, at the
independent value profile $v$,

$$
\mathbb{E}\!\left[\sum_{i=1}^n q_i(v)\right]
\le \mathbb{E}\!\left[\sum_{i=1}^n p_i(v)\right].
$$

## Depends on

- [Regular single-parameter auction model](regular-auction-model.md)
- [Virtual valuation](virtual-value.md)
- [Payment formula](../myerson-s-lemma-and-revenue-equivalence/payment-formula.md)

## Proof depends on

- [Virtual surplus maximization is monotone](virtual-surplus-maximization-is-monotone.md)
- [Myerson's Lemma 2 for one bidder](../myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on-and-utility-n.md)
- [Myerson's revenue identity (4.10)](integral-payment-mul-density.md)
- [The value law is a probability measure](is-probability-measure-value-law.md)
- [Marginalization](integral-eq-integral-integral-update.md)

## Sources

- Source: [Roger B. Myerson, *Optimal Auction Design*, Mathematics of Operations Research 6 (1981) (§5)][myerson1981optimal] (not read; unverified)
- Source: [Tim Roughgarden, *Revenue-Maximizing Auctions*, Stanford University, CS364A Lecture 5 (2013) (§3.1)][roughgarden2013revenue] (not read; unverified)

[myerson1981optimal]: https://doi.org/10.1287/moor.6.1.58
[roughgarden2013revenue]: http://theory.stanford.edu/~tim/f13/l/l5.pdf
