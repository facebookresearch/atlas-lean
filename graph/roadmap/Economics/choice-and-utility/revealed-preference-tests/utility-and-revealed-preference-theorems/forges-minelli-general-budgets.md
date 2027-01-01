# Forges–Minelli: Afriat’s theorem for general budget sets

Forges and Minelli extended Afriat's theorem from linear budgets to arbitrary monotone budget sets, with generalized Afriat inequalities and a constructive continuous increasing utility.

**Setting.** Let $L \ge 1$. Observations $t = 1, \dots, T$, with $T \ge 1$, consist of $x^t \in \mathbb{R}^L_+$ and budgets $B^t = \{x \in \mathbb{R}^L_+ : g^t(x) \le 0\}$, where each $g^t$ is continuous and strictly increasing ($x \ge y$, $x \ne y$ imply $g^t(x) > g^t(y)$) and $g^t(x^t) = 0$. Write $x^t R^0 x$ if $g^t(x) \le 0$ and $x^t P^0 x$ if $g^t(x) < 0$, and let $R$ be the transitive closure of $R^0$. GARP holds if $x^t R x^s$ implies that $x^s P^0 x^t$ fails, that is $g^s(x^t) \ge 0$.

**Theorem (Forges and Minelli 2009).** The following are equivalent: (i) some locally nonsatiated $u$ rationalizes the data, meaning $u(x^t) \ge u(x)$ for all $x \in B^t$; (ii) GARP; (iii) there are $U^t \in \mathbb{R}$ and $\lambda^t > 0$ with $U^s \le U^t + \lambda^t g^t(x^s)$ for all $s,t$; (iv) the data are rationalized by the continuous strictly increasing utility

$$
u(x) = \min_{1 \le t \le T} \bigl\{U^t + \lambda^t g^t(x)\bigr\}.
$$

**Remarks.** For linear $g^t(x) = p^t \cdot (x - x^t)$ this is Afriat's theorem. In (iv), $u(x^t) = U^t$ by (iii), and $u(x) \le U^t$ on $B^t$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- (i) implies (ii): if $g^s(x^t) < 0$, local nonsatiation and continuity of $g^s$ give an affordable bundle strictly better than $x^t$, contradicting $x^t R x^s$.
- (ii) implies (iii): pass to the quotient of the observations by mutual reachability under $R$, on which the revealed relation is acyclic, order the classes, and assign $U^t$ and $\lambda^t$ inductively, adapting Afriat's or Varian's algorithm to nonlinear $g^t$.
- (iii) implies (iv) by direct verification; (iv) implies (i) since strictly increasing utilities are locally nonsatiated.

## Sources

- [Forges, F. and Minelli, E. (2009). Afriat's theorem for general budget sets. Journal of Economic Theory 144, 135-145.](https://doi.org/10.1016/j.jet.2008.03.002)
