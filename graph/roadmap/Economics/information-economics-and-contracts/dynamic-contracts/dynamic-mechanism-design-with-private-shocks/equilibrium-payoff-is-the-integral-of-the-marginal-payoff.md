# The payoff increment from type zero is the integral of the diagonal marginal payoff

Let $U : [0,1] \times [0,1] \to \mathbb{R}$ and $P : [0,1] \to \mathbb{R}$, and let $W(e, \hat e) = U(e, \hat e) - P(\hat e)$: an agent whose type is $e$ and who reports $\hat e$ gets gross payoff $U(e, \hat e)$ and pays $P(\hat e)$. Suppose:

1. *truth-telling is optimal*: $W(e, e) \ge W(e, \hat e)$ for all $e, \hat e \in [0,1]$;
2. the *equilibrium payoff* $\Pi(e) = W(e, e)$ is Lipschitz on $[0,1]$;
3. there is a Lebesgue-null set $N \subseteq [0,1]$ such that for every $e \in [0,1] \setminus N$ the map $y \mapsto U(y, e)$ is differentiable at $y = e$ (one-sided at an endpoint), with derivative $D(e)$.

Then $D$, extended to $N$ in any way, is Lebesgue integrable on $[0,1]$, and

$$
\Pi(e) = \Pi(0) + \int_0^e D(y)\, dy \qquad \text{for every } e \in [0,1] .
$$

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

- [Envelope inequalities at an optimal choice](../../../../Analysis/real-functions/differential-calculus/envelope-theorems-for-arbitrary-choice-sets/envelope-inequalities-at-an-optimal-choice.md)
- [Lebesgue's theorem: a non-decreasing function on the real line is differentiable almost everywhere](../../../../Analysis/real-functions/differential-calculus/monotone-differentiable-almost-everywhere.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Remarks

The source's claims beyond the statement above. Eső and Szentes, after the proof of Proposition 1 (Section 3.1): "By Proposition 1, for a given decision–action rule, incentive compatibility constraints pin down the expected payments conditional on $\varepsilon_0$ uniquely up to a constant in both the benchmark case and the original model".

## Expansion

Extend $\Pi$ to $\mathbb{R}$ by $\Pi(e) = \Pi(0)$ for $e < 0$ and $\Pi(e) = \Pi(1)$ for $e > 1$; the extension has the same Lipschitz constant $K$. Then $e \mapsto \Pi(e) + Ke$ and $e \mapsto Ke$ are non-decreasing, so $\Pi$ is differentiable at almost every point.

Fix $e \in (0,1) \setminus N$ at which $\Pi$ is differentiable. Apply the envelope inequalities with choice set $X = [0,1]$ (the report) and objective $f(\hat e, t) = W(t, \hat e)$. By assumption 1, $V(t) = \sup_{\hat e} W(t, \hat e) = W(t, t) = \Pi(t)$, and $\hat e = e$ is optimal at $t = e$. The partial derivative $f_t(e, e)$ is the derivative of $y \mapsto U(y, e) - P(e)$ at $y = e$, which is $D(e)$. So $\Pi'(e) = D(e)$, and $D = \Pi'$ almost everywhere on $[0,1]$.

Because $\Pi$ is $K$-Lipschitz on $[0,1]$, it is absolutely continuous on $[0,1]$: this is Mathlib's `LipschitzOnWith.absolutelyContinuousOnInterval`, which takes $f : \mathbb{R} \to X$ Lipschitz on the closed interval between $a$ and $b$ and concludes that $f$ is absolutely continuous on that interval. At every point where $\Pi$ is differentiable its difference quotients are bounded by $K$, so $|\Pi'| \le K$ there. With $\Pi'$ taken to be $0$ where $\Pi$ is not differentiable, $\Pi'$ is measurable, as an almost-everywhere limit of continuous difference quotients, and bounded, so it is integrable on $[0,1]$; $D$, which agrees with it almost everywhere, is Lebesgue measurable and integrable with the same integrals. The fundamental theorem of calculus for absolutely continuous functions gives $\Pi(e) - \Pi(0) = \int_0^e \Pi' = \int_0^e D$. (The envelope step and the recovery of the payoff from its derivative follow the source's proof of Proposition 1, which uses its Lemma 3 for the Lipschitz property and Theorem 1 of Milgrom and Segal; the rest is derived, not stated in the source.)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: the proof of Proposition 1 (Section 3.1), which writes the agent's time-0 reporting payoff as

    $$
    W(\varepsilon_0, \hat\varepsilon_0) = U(\varepsilon_0, \hat\varepsilon_0) - P(\hat\varepsilon_0),
    $$

    uses that the equilibrium payoff is Lipschitz (its Lemma 3), applies Theorem 1 of Milgrom and Segal (2002) almost everywhere, and recovers the payoff from its derivative. This page states that step in abstract form. Read in the published version (open access, CC BY-NC 3.0).

- P. Milgrom and I. Segal, "Envelope Theorems for Arbitrary Choice Sets", *Econometrica* 70(2) (2002), 583–601, <https://doi.org/10.1111/1468-0262.00296>: Section 2, Theorem 1.
