# Industry dynamics with random scrap values and setup costs

There are $N$ firms. Firm $n$ has a state $\omega_n \in \Omega = \{1, \dots, M, M + 1\}$: states $1, \dots, M$ are those of
an incumbent and state $M + 1$ that of a potential entrant; the industry state is $\omega = (\omega_1, \dots, \omega_N) \in
S = \Omega^N$, and firms discount by $\beta$. Each period: incumbents learn their scrap values and choose whether to
exit and how much to invest, and potential entrants learn their setup costs and choose whether to enter and how much
to invest; incumbents compete in the product market, incumbent $n$ earning the reduced-form profit $\pi_n(\omega)$;
exit and entry are carried out; and the investments of the remaining incumbents and of the entrants are carried out,
the industry moving to $\omega'$. Scrap values $\phi_n$ are drawn from a distribution $F$ with mean $\bar\phi$ and setup
costs $\phi^e_n$ from $F^e$ with mean $\bar\phi^e$, independently across firms and periods, each known only to its firm;
$F$ and $F^e$ have positive densities on connected supports and finite expectations: $F(y) = \int_{(-\infty, y]} f\,d\lambda$
for a measurable $f \ge 0$ with $\int f\,d\lambda = 1$ that is positive on the interior of an interval $I$ with nonempty
interior and zero outside $I$, where $\lambda$ is Lebesgue measure, $\int |\phi|\,dF(\phi) < \infty$, and likewise $F^e$ with
$f^e$ and $I^e$. For $\xi \in (0, 1)$, $F^{-1}(\xi)$ is the one point $y \in I$ with $F(y) = \xi$; when $I$ is bounded,
$F^{-1}(0)$ and $F^{-1}(1)$ are its left and right endpoints; when $I$ is unbounded below [above], the source defines
no value $F^{-1}(0)$ [$F^{-1}(1)$] (likewise for $F^{e\,-1}$).

These inverses are well defined. Let $\mu(A) = \int_A f\,d\lambda$, the probability measure with distribution function $F$.
*$F$ is continuous*: $\mu(\{x\}) = 0$ for every $x$ because $\lambda(\{x\}) = 0$, so $f\,\mathbf 1_{\{x\}} = 0$
almost everywhere and its integral is $0$, and a distribution function is continuous
exactly at the points of measure zero. *$F$ is strictly increasing on $I$*: for $a < b$ in $I$, let
$A_k = \{x \in (a, b) : f(x) \ge 1/k\}$; since $(1/k)\,\mathbf 1_{A_k} \le f\,\mathbf 1_{(a, b]}$, monotonicity of the integral
gives $\lambda(A_k)/k \le F(b) - F(a)$; the $A_k$ cover $(a, b)$, which lies in the interior of $I$ where $f > 0$, so by
countable subadditivity $b - a = \lambda((a, b)) \le \sum_k \lambda(A_k)$; hence some $\lambda(A_k) > 0$ and $F(b) > F(a)$.
*Values*: since $f = 0$ outside $I$ and single points have measure zero, $F(y) = 0$ for $y \le \inf I$ and $F(y) = 1$
for $y \ge \sup I$. When $I$ is unbounded below, the sets $(y, \infty)$ increase to $\mathbb{R}$ as $y$ decreases, so by
continuity of measure from below $F(y) = 1 - \mu((y, \infty)) \to 0$ as $y \to -\infty$; when it is unbounded above,
$(-\infty, y]$ increases to $\mathbb{R}$ and $F(y) \to 1$ as $y \to \infty$. So for every $\xi \in (0, 1)$ there are
$y_0 < y_1$ in the closure of $I$ with $F(y_0) < \xi < F(y_1)$; the intermediate value theorem on $[y_0, y_1]$ gives a
$y$ with $F(y) = \xi$, which lies in the interior of $I$ because $F$ is $0$ at and left of $\inf I$ and $1$ at and right
of $\sup I$, and strict increase on $I$ makes it the only point of $I$ with this value. When $I$ is bounded, its
endpoints are likewise the only points of its closure with $F = 0$ and $F = 1$.
An exiting incumbent receives its scrap value and leaves; an entrant pays its setup cost and becomes an incumbent at
the end of the period. Investments lie in $[0, \bar x]$ for incumbents and $[0, \bar x^e]$ for entrants. The *transition
function* $P(\omega', \omega, \chi, x) \ge 0$, with $\sum_{\omega'} P(\omega', \omega, \chi, x) = 1$, gives the probability of
moving from $\omega$ to $\omega'$ when the exit and entry decisions are $\chi \in \{0, 1\}^N$ ($\chi_n = 1$ for an incumbent
that remains or an entrant that enters) and the investments are $x$.

An *action* of firm $n$ in state $\omega$ is $u_n(\omega) = (\xi_n(\omega), x_n(\omega))$, where $\xi_n(\omega) \in [0, 1]$ is
its probability of remaining (if $\omega_n \le M$) or of entering (if $\omega_n = M + 1$), and $x_n(\omega)$ its investment; a
*stationary Markovian strategy* assigns an action to every state. Given value functions $V_n \colon S \to \mathbb{R}$ and
actions $u(\omega)$, let, for $0 < \xi < 1$,

$$R(\xi) = \int_{\phi > F^{-1}(\xi)}(\phi - \bar\phi)\,dF(\phi), \qquad S(\xi) = \int_{\phi^e < F^{e\,-1}(\xi)}(\phi^e - \bar\phi^e)\,dF^e(\phi^e),$$

the integrals of the source's local income, and let $R(0) = R(1) = S(0) = S(1) = 0$. These are the values that make $R$ and $S$ continuous on $[0, 1]$, as the continuity of $h_n$ in $u(\omega)$
in Proposition 1 of the source (p. 229) requires. Firm $n$'s *local income* is

$$h_n(\omega, u(\omega), V_n) = \pi_n(\omega) + (1 - \xi_n(\omega))\bar\phi + R(\xi_n(\omega)) + \xi_n(\omega)\Bigl\{-x_n(\omega) + \beta\,\mathbb{E}\bigl[V_n(\omega') \bigm| \omega, \omega'_n \ne M + 1, \xi_{-n}(\omega), x(\omega)\bigr]\Bigr\}$$

if $\omega_n \le M$, and

$$h_n(\omega, u(\omega), V_n) = -S(\xi_n(\omega)) + \xi_n(\omega)\Bigl\{-\bar\phi^e - x_n(\omega) + \beta\,\mathbb{E}\bigl[V_n(\omega') \bigm| \omega, \omega'_n \ne M + 1, \xi_{-n}(\omega), x(\omega)\bigr]\Bigr\}$$

if $\omega_n = M + 1$, where the expectation is over $\omega'$ under $P$ with the rivals' exit and entry decisions drawn
independently with probabilities $\xi_{-n}(\omega)$. A *stationary Markov-perfect equilibrium* is a profile of value
functions $V = (V_1, \dots, V_N)$ and strategies $u = (u_1, \dots, u_N)$ such that for every firm $n$ and state $\omega$,

$$V_n(\omega) = \sup_{\tilde u_n \in U_n(\omega)} h_n\bigl(\omega, (\tilde u_n, u_{-n}(\omega)), V_n\bigr)$$

and $u_n(\omega)$ attains this supremum, where $U_n(\omega) = [0, 1] \times [0, \bar x]$ for an incumbent and
$[0, 1] \times [0, \bar x^e]$ for a potential entrant.

*The completion is continuous, unique, and agrees with the pure choices.* Let $g(\phi) = |\phi| + |\bar\phi|$, which is
$F$-integrable because $\int |\phi|\,dF < \infty$. Take $\xi_k \in (0, 1)$ with $\xi_k \to \xi_0 \in [0, 1]$ and put
$y_k = F^{-1}(\xi_k)$. (i) If $0 < \xi_0 < 1$, then $y_k \to y_0 = F^{-1}(\xi_0)$: $y_0$ lies in the interior of $I$, so for
small $\varepsilon > 0$ the points $y_0 \pm \varepsilon$ lie in $I$ and $F(y_0 - \varepsilon) < \xi_0 < F(y_0 + \varepsilon)$ by
strict increase; hence $F(y_0 - \varepsilon) < \xi_k < F(y_0 + \varepsilon)$ for large $k$, and strict increase again gives
$|y_k - y_0| < \varepsilon$. (ii) If $\xi_0 = 1$, then $y_k \to \sup I$, which is $+\infty$ when $I$ is unbounded above:
for $y \in I$ below $\sup I$, $F(y) < 1$ by strict increase, so $\xi_k > F(y)$ for large $k$, and then $y_k > y$.
(iii) If $\xi_0 = 0$, then likewise $y_k \to \inf I$, which is $-\infty$ when $I$ is unbounded below. So
$\mathbf 1\{\phi > y_k\}$ tends to $\mathbf 1\{\phi > y_0\}$ for $\phi \ne y_0$ in case (i), to $0$ for $\phi < \sup I$ in
case (ii), and to $1$ for $\phi > \inf I$ in case (iii); the exceptional sets $\{y_0\}$, $\{\phi \ge \sup I\}$ and
$\{\phi \le \inf I\}$ are $F$-null, since single points are null and $f = 0$ outside $I$. The integrands
$\mathbf 1\{\phi > y_k\}(\phi - \bar\phi)$ therefore converge $F$-almost everywhere to $\mathbf 1\{\phi > y_0\}(\phi - \bar\phi)$,
to $0$ and to $\phi - \bar\phi$ respectively, and each differs from its limit by at most $2g$ in absolute value. The
dominated convergence theorem gives $\int |\text{integrand} - \text{limit}|\,dF \to 0$, and with additivity and the
bound $|\int h\,dF| \le \int |h|\,dF$ this gives $R(\xi_k) \to R(\xi_0)$ in case (i), $R(\xi_k) \to 0$ in case (ii), and
$R(\xi_k) \to \int (\phi - \bar\phi)\,dF = \bar\phi - \bar\phi = 0$ in case (iii), as $\int \phi\,dF = \bar\phi$ and the
constant $\bar\phi$ integrates to $\bar\phi$ under the probability $F$. So $R$ is continuous on $[0, 1]$, and since a
sequence has at most one limit, $0$ is the only value at $0$ and at $1$ that makes it continuous. The same argument
with $\mathbf 1\{\phi^e < y_k\}$ gives $S(\xi_k) \to 0$ as $\xi_k \to 0$ and $S(\xi_k) \to \int (\phi^e - \bar\phi^e)\,dF^e = 0$
as $\xi_k \to 1$, so $S$ is continuous on $[0, 1]$ and its completion is unique too. When $I$ is bounded, the
footnote's values agree: the source's integral at $F^{-1}(1) = \sup I$ is over the null set $\{\phi > \sup I\}$, hence
$0$, and at $F^{-1}(0) = \inf I$ it is $\int (\phi - \bar\phi)\,dF$ minus the integral over the null set
$\{\phi \le \inf I\}$, hence $0$; likewise for $S$. At the endpoints the local income is the expected payoff of the
pure choice: an incumbent that exits for every draw ($\xi_n(\omega) = 0$) receives $\pi_n(\omega) + \bar\phi$, its expected
scrap value being $\bar\phi$; one that remains for every draw ($\xi_n(\omega) = 1$) receives

$$\pi_n(\omega) - x_n(\omega) + \beta\,\mathbb{E}[V_n(\omega') \mid \omega, \omega'_n \ne M + 1, \xi_{-n}(\omega), x(\omega)];$$

an entrant that never enters receives $0$; and one that enters for every draw receives

$$-\bar\phi^e - x_n(\omega) + \beta\,\mathbb{E}[V_n(\omega') \mid \omega, \omega'_n \ne M + 1, \xi_{-n}(\omega), x(\omega)],$$

its expected setup cost being $\bar\phi^e$.

## Depends on

None.

## Proof depends on

- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)
- [The cdf is continuous exactly at the non-atoms](../../../../Probability/distributions/distribution-functions/cumulative-distribution-function/continuous-at-cdf-iff-measure-singleton.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md):
  $f\,\mathbf 1_{\{x\}} = 0$ almost everywhere, so $\mu(\{x\}) = 0$, and integrals over the $F$-null sets above are $0$.
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md):
  $\int |\text{integrand} - \text{limit}|\,dF \to 0$ under the dominator $2g$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md):
  $|\int h\,dF| \le \int |h|\,dF$.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md):
  splitting the integrals into a limit term and a difference.
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md):
  $\int \bar\phi\,dF = \bar\phi$.

## Sources

- U. Doraszelski and M. Satterthwaite, "Computable Markov-perfect industry dynamics", *RAND Journal of Economics* 41(2):215–243, 2010, <https://doi.org/10.1111/j.1756-2171.2010.00097.x>, Section 2: states and firms, timing, incumbents and potential entrants (p. 219–220), transition
  probabilities and equation (1) (p. 221), the inverse distribution functions of footnote 12 (p. 223) and the
  densities of Assumption 1(iv) (p. 228), the incumbent's and the entrant's problems with equations (2)–(7)
  (pp. 222–224), actions, strategies, the local income function (8)–(10) and the equilibrium (pp. 224–225). Proposition 1 (p. 229), for the continuity of the local income in $u(\omega)$, which fixes the values of its
  integrals at $\xi = 0$ and $\xi = 1$.
