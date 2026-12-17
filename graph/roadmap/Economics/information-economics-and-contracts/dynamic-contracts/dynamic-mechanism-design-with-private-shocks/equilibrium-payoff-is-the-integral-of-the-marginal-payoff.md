# The payoff increment from type zero is the integral of the diagonal marginal payoff

Let $U : [0,1] \times [0,1] \to \mathbb{R}$ and $P : [0,1] \to \mathbb{R}$, and let $W(e, \hat e) = U(e, \hat e) - P(\hat e)$: an agent whose type is $e$ and who reports $\hat e$ gets gross payoff $U(e, \hat e)$ and pays $P(\hat e)$. Suppose:

1. *truth-telling is optimal*: $W(e, e) \ge W(e, \hat e)$ for all $e, \hat e \in [0,1]$;
2. the *equilibrium payoff* $\Pi(e) = W(e, e)$ is Lipschitz on $[0,1]$;
3. there is a Lebesgue-null set $N \subseteq [0,1]$ such that for every $e \in [0,1] \setminus N$ the map $y \mapsto U(y, e)$ is differentiable at $y = e$ (one-sided at an endpoint), with derivative $D(e)$.

Then $D$, extended to $N$ in any way, is Lebesgue integrable on $[0,1]$, and

$$
\Pi(e) = \Pi(0) + \int_0^e D(y)\, dy \qquad \text{for every } e \in [0,1] .
$$

## Remarks

The source's claims beyond the statement above. Eső and Szentes, after the proof of Proposition 1 (Section 3.1): by Proposition 1, once the decision–action rule is fixed, the constraints of incentive compatibility fix, up to an additive constant, the conditional expected payments given $\varepsilon_0$, both in the benchmark case and in the original model.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: the proof of Proposition 1 (Section 3.1, pp. 117–118), which writes the agent's time-0 reporting payoff as

    $$
    W(\varepsilon_0, \hat\varepsilon_0) = U(\varepsilon_0, \hat\varepsilon_0) - P(\hat\varepsilon_0),
    $$

    uses that the equilibrium payoff is Lipschitz (its Lemma 3, p. 132), applies Theorem 1 of Milgrom and Segal (2002) almost everywhere, and recovers the payoff from its derivative. This page states that step in abstract form: the statement for arbitrary gross payoffs on the type–report square and payments depending only on the report, with the derivative off a null set as a hypothesis, and the integrability of $D$ whatever its values on $N$, are derived here. Numbering of the published version (open access, CC BY-NC 3.0).

- P. Milgrom and I. Segal, "Envelope Theorems for Arbitrary Choice Sets", *Econometrica* 70(2) (2002), 583–601, <https://doi.org/10.1111/1468-0262.00296>: Section 2, Theorem 1.
