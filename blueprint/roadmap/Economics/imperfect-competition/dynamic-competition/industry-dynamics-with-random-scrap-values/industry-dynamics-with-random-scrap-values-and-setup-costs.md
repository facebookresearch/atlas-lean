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
*$F$ is continuous*: $\mu(\{x\}) = 0$ for every $x$ because $\lambda(\{x\}) = 0$, and a distribution function is continuous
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
actions $u(\omega)$, firm $n$'s *local income* is

$$h_n(\omega, u(\omega), V_n) = \pi_n(\omega) + (1 - \xi_n(\omega))\bar\phi + \int_{\phi_n > F^{-1}(\xi_n(\omega))}(\phi_n - \bar\phi)\,dF(\phi_n) + \xi_n(\omega)\Bigl\{-x_n(\omega) + \beta\,\mathbb{E}\bigl[V_n(\omega') \bigm| \omega, \omega'_n \ne M + 1, \xi_{-n}(\omega), x(\omega)\bigr]\Bigr\}$$

if $\omega_n \le M$, and

$$h_n(\omega, u(\omega), V_n) = -\int_{\phi^e_n < F^{e\,-1}(\xi_n(\omega))}(\phi^e_n - \bar\phi^e)\,dF^e(\phi^e_n) + \xi_n(\omega)\Bigl\{-\bar\phi^e - x_n(\omega) + \beta\,\mathbb{E}\bigl[V_n(\omega') \bigm| \omega, \omega'_n \ne M + 1, \xi_{-n}(\omega), x(\omega)\bigr]\Bigr\}$$

if $\omega_n = M + 1$, where the expectation is over $\omega'$ under $P$ with the rivals' exit and entry decisions drawn
independently with probabilities $\xi_{-n}(\omega)$. A *stationary Markov-perfect equilibrium* is a profile of value
functions $V = (V_1, \dots, V_N)$ and strategies $u = (u_1, \dots, u_N)$ such that for every firm $n$ and state $\omega$,

$$V_n(\omega) = \sup_{\tilde u_n \in U_n(\omega)} h_n\bigl(\omega, (\tilde u_n, u_{-n}(\omega)), V_n\bigr)$$

and $u_n(\omega)$ attains this supremum, where $U_n(\omega) = [0, 1] \times [0, \bar x]$ for an incumbent and
$[0, 1] \times [0, \bar x^e]$ for a potential entrant.

## Depends on

None.

## Proof depends on

- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)
- [The cdf is continuous exactly at the non-atoms](../../../../Probability/distributions/distribution-functions/cumulative-distribution-function/continuous-at-cdf-iff-measure-singleton.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- U. Doraszelski and M. Satterthwaite, "Computable Markov-perfect industry dynamics", *RAND Journal of Economics* 41(2):215–243, 2010, <https://doi.org/10.1111/j.1756-2171.2010.00097.x>, Section 2: states and firms, timing, incumbents and potential entrants (p. 219–220), transition
  probabilities and equation (1) (p. 221), the inverse distribution functions of footnote 12 (p. 223) and the
  densities of Assumption 1(iv) (p. 228), the incumbent's and the entrant's problems with equations (2)–(7)
  (pp. 222–224), actions, strategies, the local income function (8)–(10) and the equilibrium (pp. 224–225).
