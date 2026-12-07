# Generalized extreme-value distribution function

For real location `μ`, positive scale `σ`,
and real shape `ξ`, the generalized extreme-value law has a distribution function with the four
displayed branches, where `z = (x - μ) / σ`. Shape zero is Gumbel, positive shape is Fréchet (a
heavy right tail), and negative shape is reverse-Weibull (a finite upper endpoint). Endpoint
equality belongs to the constant branches. The Stieltjes bundle supplies monotonicity and right
continuity, and `IsDistributionFunction` supplies the limits zero and one at the two infinities.

[qrm]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=5
[davis]: https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=5

## Sources

- [QRM Tutorial, *Extreme value theory*][qrm], §5.1.1, Definition 5.2 and Theorem 5.3; §5.1.2, Theorem 5.7; [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*][davis], Strasbourg (2008), slide 9.
