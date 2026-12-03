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

*Inverse utility.* $U^{-1} \colon U(J) \to J$ is strictly increasing. It is continuous at each $a \in U(J)$: for $\varepsilon > 0$ with
$[U^{-1}(a) - \varepsilon, U^{-1}(a) + \varepsilon] \subseteq J$, every $b$ strictly between $U(U^{-1}(a) - \varepsilon)$ and $U(U^{-1}(a) + \varepsilon)$, an interval around $a$, has
$|U^{-1}(b) - U^{-1}(a)| < \varepsilon$. Since $U(U^{-1}(b)) = b$ on the open set $U(J)$, the [derivative of a local inverse](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-local-inverse.md)
gives $(U^{-1})'(a) = 1/U'(U^{-1}(a))$. Put $C(c, \Delta U') = U^{-1}(U(c) + \Delta U')$, defined when $U(c) + \Delta U' \in U(J)$; then $C(c^u, \Delta U) = c^e$, and by the
[chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) (over $\mathbb{R}$), the [sum rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md) and the
[derivative of a constant function](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-constant-function.md), $C(\cdot, \Delta U)$ has derivative $U'(c^u)/U'(c^e)$ at $c^u$ and $C(c^u, \cdot)$ has
derivative $1/U'(c^e)$ at $\Delta U$.

*Employment and producers.* Write $e(\theta') = e^s(f(\theta'), \Delta U)$, $l(\theta') = e(\theta') f(\theta')$, and $e^s_f$, $e^s_{\Delta U}$ for the partial derivatives of
$e^s$ at $(f(\theta), \Delta U)$. Since $f(\theta) = \theta q(\theta) > \rho\theta > 0$, the chain rule and the [product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)
give $e'(\theta) = e^s_f f'(\theta)$ and

$$l'(\theta) = f'(\theta)\,(f(\theta) e^s_f + e) = \frac{l}{\theta}(1 - \eta)(1 + \varepsilon^f),$$

using $1 - \eta = \theta f'/f$ and
$\varepsilon^f = (f/e)\, e^s_f$. In $\Delta U'$ at fixed $\theta$, $l$ has derivative $e^s_{\Delta U} f(\theta) = (1 - l)\,\varepsilon^m/\Delta U$ by the definition of $\varepsilon^m$.
Because $1 + \tau = q/(q - \rho)$ and $l/q = \theta e$, producers are $n = l - \rho\theta e = e\,(f - \rho\theta)$, so by the product rule, the
[difference rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/difference-rule-for-derivatives.md), the constant function and the [identity](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-identity.md),
$n'(\theta) = e'(\theta)(f - \rho\theta) + e\,(f' - \rho)$. With $w = y'(n)/(1 + \tau) = y'(n)(f - \rho\theta)/f$, $\tau = \rho\theta/(f - \rho\theta)$ and
$\theta f' - f = -\eta f$, this gives

$$y'(n)\, n'(\theta) - w\, l'(\theta) = w e \rho(\theta f' - f)/(f - \rho\theta) = -\frac{l}{\theta}\,\eta\,\tau\, w.$$

In $\Delta U'$, $n$ is
$l/(1 + \tau(\theta))$ with $\tau(\theta)$ fixed, so $y(n)$ has derivative $w$ times that of $l$.

*Continuity of $c^u$.* At fixed $\Delta U$ put $G(\theta', c) = y(n(\theta')) - l(\theta')\,(C(c, \Delta U) - c) - c$; the budget equation
$y(n) = l\,c^e + (1 - l)\,c^u$ reads $G(\theta', c^u(\theta', \Delta U)) = 0$. Functions differentiable at a point are continuous there
($g(x + h) - g(x) = g'(x) h + o(h)$), so $y(n(\cdot))$ and $l(\cdot)$ are continuous at $\theta$, and $0 < l(\theta') < 1$ for $\theta'$ near $\theta$. For such
$\theta'$, $c \mapsto l(\theta') C(c, \Delta U) + (1 - l(\theta'))\,c$ is strictly increasing on the interval where $C(\cdot, \Delta U)$ is defined, so $G(\theta', \cdot)$ is
strictly decreasing there. For small $\varepsilon > 0$, $G(\theta, c^u - \varepsilon) > 0 > G(\theta, c^u + \varepsilon)$; both signs persist for $\theta'$ near $\theta$, and
then $G(\theta', c^u(\theta', \Delta U)) = 0$ forces $|c^u(\theta', \Delta U) - c^u| < \varepsilon$. The same argument, with

$$G(\Delta U', c) = y(n(\Delta U')) - l(\Delta U')(C(c, \Delta U') - c) - c$$

and the continuity of $U^{-1}$, shows that $c^u(\theta, \cdot)$ is continuous at $\Delta U$.

*Derivatives of $c^u$.* Let $c_h = c^u(\theta + h, \Delta U)$ and $D(c) = C(c, \Delta U) - c$, so that $D(c^u) = c^e - c^u$ and $D'(c^u) = U'(c^u)/U'(c^e) - 1$.
Subtracting the budget equations at $\theta + h$ and $\theta$ and using $D(c_h) - D(c^u) = (D'(c^u) + o(1))(c_h - c^u)$, which holds as $c_h \to c^u$,

$$(c_h - c^u)\,\big[1 + l D'(c^u) + o(1)\big] = y(n(\theta + h)) - y(n(\theta)) - \big(l(\theta + h) - l(\theta)\big)\, D(c_h).$$

Here $1 + l D'(c^u) = (1 - l) + l\,U'(c^u)/U'(c^e) = U'(c^u)/\phi > 0$, so dividing by $h$ and letting $h \to 0$,

$$U'(c^u)\,\partial c^u/\partial\theta = \phi\,\big[y'(n)\,n'(\theta) - l'(\theta)(c^e - c^u)\big].$$

In $\Delta U'$, with $c_h = c^u(\theta, \Delta U + h)$, the expansion

$$C(c_h, \Delta U + h) - c^e = \big(U'(c^u)(c_h - c^u) + h\big)/U'(c^e) + o(|c_h - c^u| + |h|)$$

gives in the same way first $c_h - c^u = O(h)$ and then

$$U'(c^u)\,\partial c^u/\partial \Delta U = \phi\,\big[w\,\partial l/\partial \Delta U - (c^e - c^u)\,\partial l/\partial\Delta U - l/U'(c^e)\big].$$

*Welfare.*

$$SW(\theta', \Delta U) = e(\theta') f(\theta')\,\Delta U + U(c^u(\theta', \Delta U)) - \psi(e(\theta')).$$

The first and last terms have derivative

$$\Delta U\,(e' f + e f') - \psi'(e)\, e' = \Delta U\, e f' = \frac{l}{\theta}(1 - \eta)\,\Delta U,$$

because the first-order condition $\psi'(e) = f\,\Delta U$ cancels the
terms in $e'$. Adding $U'(c^u)\,\partial c^u/\partial\theta$ and using $w - (c^e - c^u) = w R$,

$$\frac{\partial SW}{\partial\theta} = \frac{l}{\theta}(1 - \eta)\Delta U + \phi\,\frac{l}{\theta}\,w\,\big[(1 - \eta)(1 + \varepsilon^f) R - \eta\,\tau(\theta)\big],$$

which is the first formula. In $\Delta U'$ the same cancellation leaves $e f = l$, so

$$\partial SW/\partial\Delta U = l + \phi\,\big[(1 - l)\,\varepsilon^m w R/\Delta U - l/U'(c^e)\big];$$

since $1 - \phi/U'(c^e) = \phi\,(1 - l)\big(1/U'(c^u) - 1/U'(c^e)\big)$
by the definition of $\phi$, this is the second formula, and factoring out $\varepsilon^m \neq 0$ gives the last one.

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
  The source calls the cancellation of the effort terms the envelope theorem; this page proves it from the first-order condition (3), and states
  interior effort and the differentiability of the partial maps of $e^s$ (used in the source's Definitions 2 and 3) as hypotheses. The source
  differentiates the budget equation implicitly; this page derives the continuity and the derivatives of $c^u$ from the stated hypotheses, takes
  $U$ to be a strictly increasing bijection of open intervals with $U' > 0$ (the source divides by $U'$ in (12)), and computes the derivative of
  producers from $n = e(f - \rho\theta)$ instead of the elasticity of $1 + \tau$. It states the derivative in $\Delta U$ without dividing by $\varepsilon^m$,
  and the source's form (11) when $\varepsilon^m \neq 0$.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, lemma, proposition and equation locators above were read there.
