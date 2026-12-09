
# The steady-state growth function is increasing

In the [growth model with copying from leaders](growth-with-copying-from-leaders.md), suppose $\gamma \ge 1$. Then $\Psi$ is strictly increasing on every interval of growth factors $x > 0$ on which $C(x) < 1$ and $x^{(1 + \beta)(\gamma - 1)} > \rho$.

## Depends on

- [Growth with copying from leaders](growth-with-copying-from-leaders.md)

## Proof depends on

The proof is a computation; it cites no outside theorem.

Write $P(x) = \frac1\rho x^{(1 + \beta)(\gamma - 1)} - 1$ and $Q(x) = x C'(x)/(1 - C(x))$, so $\Psi = P Q$ and $\Psi' = P' Q + P Q'$. On the interval, $P > 0$, and

$$P'(x) = \frac{(1 + \beta)(\gamma - 1)}{\rho}\, x^{(1 + \beta)(\gamma - 1) - 1} \ge 0 \quad\text{since } \gamma \ge 1,$$

while $Q > 0$ because $C' > 0$ and $C < 1$. Moreover

$$Q'(x) = \frac{C'(x)}{1 - C(x)} + x\, \frac{C''(x)(1 - C(x)) + C'(x)^2}{(1 - C(x))^2} > 0,$$

because $C' > 0$, $C'' > 0$ and $C < 1$. Hence $\Psi' = P' Q + P Q' > 0$ on the interval.

## Sources
- J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", *American Economic Review* 92(5):1290–1307, 2002, <https://doi.org/10.1257/000282802762024511> (version read: the typeset journal article): Section III.A, Lemma 1, and its proof in the Appendix, which works where $\frac1\rho x^{(1 + \beta)(\gamma - 1)} > 1$, a consequence of the requirement $1 + r > x^{1 + \beta}$ for an equilibrium; this page states the lemma on that range.
