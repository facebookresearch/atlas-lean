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

- [Touching differentiable functions have equal derivatives](../../../consumer-theory/has-fderiv-at-eq-of-eventually-le-of-eq.md)
- [Lebesgue's theorem: a non-decreasing function on the real line is differentiable almost everywhere](../../../../Analysis/real-functions/differential-calculus/almost-everywhere-differentiability/monotone-differentiable-almost-everywhere.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Remarks

The source's claims beyond the statement above. Eső and Szentes, after the proof of Proposition 1 (Section 3.1): by Proposition 1, once the decision–action rule is fixed, the constraints of incentive compatibility fix, up to an additive constant, the conditional expected payments given $\varepsilon_0$, both in the benchmark case and in the original model.

## Expansion

Fix $e \in (0,1) \setminus N$ at which $\Pi$ is differentiable. The envelope step compares two functions that touch at $e$: the payoff $t \mapsto W(t, e)$ of reporting $e$, and the equilibrium payoff $\Pi$. By assumption 1, $W(t, e) \le W(t, t) = \Pi(t)$ for every $t \in [0,1]$, with equality at $t = e$. The derivative of $t \mapsto W(t, e) = U(t, e) - P(e)$ at $t = e$ is $D(e)$, so, as touching differentiable functions have equal derivatives, $\Pi'(e) = D(e)$, and $D = \Pi'$ almost everywhere on $[0,1]$.

The fundamental theorem of calculus for absolutely continuous functions gives $\Pi(e) - \Pi(0) = \int_0^e \Pi' = \int_0^e D$. (The envelope step and the recovery of the payoff from its derivative follow the source's proof of Proposition 1, which uses its Lemma 3 for the Lipschitz property and Theorem 1 of Milgrom and Segal.)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: the proof of Proposition 1 (Section 3.1), which writes the agent's time-0 reporting payoff as

    $$
    W(\varepsilon_0, \hat\varepsilon_0) = U(\varepsilon_0, \hat\varepsilon_0) - P(\hat\varepsilon_0),
    $$

    uses that the equilibrium payoff is Lipschitz (its Lemma 3), applies Theorem 1 of Milgrom and Segal (2002) almost everywhere, and recovers the payoff from its derivative. This page states that step in abstract form. Read in the published version (open access, CC BY-NC 3.0).

- P. Milgrom and I. Segal, "Envelope Theorems for Arbitrary Choice Sets", *Econometrica* 70(2) (2002), 583–601, <https://doi.org/10.1111/1468-0262.00296>: Section 2, Theorem 1.
