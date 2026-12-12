# Entrant's best price against a two-good bundle

In the [model of a bundle and a one-product entrant](bundle-and-one-product-entrant.md) with $n = 2$, let the incumbent
sell the bundle of $A$ and $B$ at price $x \in (0, 1]$ and let the entrant sell a substitute for $B$ at price
$p_e \in [0, x]$. The entrant sells to the consumers with $\alpha_B \ge p_e$ and $\alpha_A \le x - p_e$, so its profit
is

$$\Pi_e(p_e) = p_e\,(1 - p_e)\,(x - p_e),$$

and over $p_e \in [0, x]$ this profit is maximized at

$$p_e^* = \frac{1 + x}{3} - \frac13\sqrt{1 - x + x^2},$$

which satisfies $x/3 \le p_e^* < x/3 + 0.045$.

A maximizer exists because $\Pi_e$ is continuous on the compact interval $[0, x]$. Since $\Pi_e$ vanishes at $0$ and $x$
and is positive between them, a maximizer is interior and so a local maximum of the cubic $\Pi_e$ on $\mathbb{R}$. Expanding,

$$\Pi_e(p + h) - \Pi_e(p) = h\bigl(x - 2(1 + x)p + 3p^2\bigr) + h^2\bigl(3p - 1 - x\bigr) + h^3,$$

so $\Pi_e$ has derivative $x - 2(1 + x)p + 3p^2 = (1 - 2p)(x - p) - p(1 - p)$ at $p$, and the maximizer solves
$3p^2 - 2(1 + x)p + x = 0$. Of its two roots $\tfrac{1 + x}{3} \pm \tfrac13\sqrt{1 - x + x^2}$, the larger is at least $x$, because
$\sqrt{1 - x + x^2} \ge 2x - 1$: this is clear when $2x - 1 < 0$, and otherwise squaring gives the equivalent
$1 - x + x^2 \ge 4x^2 - 4x + 1$, that is $x(1 - x) \ge 0$. So the larger root lies in $[0, x]$ only when it equals $x$, where
$\Pi_e$ vanishes, and the maximizer is the smaller root. The bounds follow
from $3/4 \le 1 - x + x^2 \le 1$ on $[0, 1]$.

## Depends on

- [Bundle and one-product entrant with uniform valuations](bundle-and-one-product-entrant.md)

## Proof depends on

The proof uses the definitions of the bundle and one-product entrant model, listed under Depends on, together with:

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Fermat's theorem at a local maximum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)

## Sources

- B. Nalebuff, "Bundling as an entry barrier", *Quarterly Journal of Economics* 119(1):159–187, 2004, <https://doi.org/10.1162/003355304772839551>: the entrant's market against the bundle (Section II.B, Figure II, p. 168), Proposition 1 and
  Corollary 1 with their proofs in the Appendix, p. 185.
