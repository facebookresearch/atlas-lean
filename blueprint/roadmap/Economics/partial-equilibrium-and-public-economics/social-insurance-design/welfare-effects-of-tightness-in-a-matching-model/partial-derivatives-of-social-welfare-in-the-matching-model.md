# Partial derivatives of social welfare in the matching model

In the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md), fix a utility gain from work $\Delta U$ and a tightness
$\theta > 0$ with $q(\theta) > \rho$, and write $e = e^s(f(\theta), \Delta U)$, $l = l^s(\theta, \Delta U)$, $n = l/(1 + \tau(\theta))$, $c^u = c^u(\theta, \Delta U)$ and
$c^e$ for the effort, employment, producers and consumption levels of the feasible allocation indexed by $(\theta, \Delta U)$. Suppose:

1. $U$ is a strictly increasing bijection of an open interval $J$ onto an open interval $U(J)$, differentiable on $J$ with $U' > 0$, and
   $c^u, c^e \in J$;
2. for every $(\theta', \Delta U')$ near $(\theta, \Delta U)$, $c^u(\theta', \Delta U')$ is defined: it solves the budget equation of the model, with both
   consumption levels in $J$;
3. $f$ is differentiable at $\theta$, $y$ at $n$ and $\psi$ at $e$; the partial maps $e^s(\cdot, \Delta U)$ and $e^s(f(\theta), \cdot)$ are differentiable at
   $f(\theta)$ and at $\Delta U$; and effort is interior, so that the first-order condition $\psi'(e) = f(\theta)\,\Delta U$ holds;
4. $e > 0$, $0 < l < 1$, $\eta < 1$, $w > 0$ and $c^u < c^e$ (so $\Delta U > 0$).

Then $\theta' \mapsto SW(\theta', \Delta U)$ is differentiable at $\theta$ and $\Delta U' \mapsto SW(\theta, \Delta U')$ is differentiable at $\Delta U$, with

$$\frac{\partial SW}{\partial \theta} = \frac{l}{\theta}\,(1 - \eta)\,\phi\,w\,\Big[\frac{\Delta U}{\phi\, w} + R\,(1 + \varepsilon^f) - \frac{\eta}{1 - \eta}\,\tau(\theta)\Big],$$

$$\frac{\partial SW}{\partial \Delta U} = (1 - l)\,\phi\,\Big[\frac{w}{\Delta U}\,\varepsilon^m R - l\,\Big(\frac{1}{U'(c^e)} - \frac{1}{U'(c^u)}\Big)\Big],$$

where $R$, $\varepsilon^f$, $\varepsilon^m$ and $\phi > 0$ are the model's statistics at $(\theta, \Delta U)$. When $\varepsilon^m \neq 0$ the second derivative equals

$$(1 - l)\,\dfrac{\phi\, w}{\Delta U}\,\varepsilon^m \Big[R - \dfrac{l}{\varepsilon^m}\,\dfrac{\Delta U}{w}\Big(\dfrac{1}{U'(c^e)} - \dfrac{1}{U'(c^u)}\Big)\Big].$$

## Proof

The source proves both formulas (proof of Lemma 1). Since workers choose effort to maximize expected utility, the envelope theorem
removes the effort terms, so that $\partial SW/\partial\theta = \frac{l}{\theta}(1 - \eta)\,\Delta U + U'(c^u)\,\partial c^u/\partial\theta$ and
$\partial SW/\partial\Delta U = l + U'(c^u)\,\partial c^u/\partial\Delta U$ (equations (13) and (16)). Implicit differentiation of the budget
equation gives the consumption changes (15) and (17); inserting them and introducing $\phi$ gives (10) and (18), and the identity
$1/\phi - 1/U'(c^e) = -(1 - l)\big(1/U'(c^e) - 1/U'(c^u)\big)$ turns (18) into the second formula and (11).

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Derivative of a local inverse](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-local-inverse.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Difference rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md)
- [Derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md)
- [Derivative of the identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section II.B, Lemma 1 and its proof, equations (10)–(18).
  The page states interior effort, the differentiability of the partial maps of $e^s$ (used in the source's Definitions 2 and 3) and the
  conditions on $U$ (the source divides by $U'$ in (12)) as hypotheses. It states the derivative in $\Delta U$ in the form (18) combined with
  the identity that follows it in the source, without dividing by $\varepsilon^m$, and the source's form (11) when $\varepsilon^m \neq 0$.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, lemma, proposition and equation locators above were read there.
