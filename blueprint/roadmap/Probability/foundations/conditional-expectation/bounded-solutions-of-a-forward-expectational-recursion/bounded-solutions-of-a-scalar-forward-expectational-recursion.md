# Bounded solutions of a scalar forward expectational recursion

Let $(\Omega, \mathcal F, P)$ be a probability space with a filtration $\mathcal F_0 \subseteq \mathcal F_1 \subseteq \cdots \subseteq \mathcal F$,
indexed by $t \in \mathbb N = \{0, 1, 2, \dots\}$, and let $\nu \in \mathbb R$. Call a real process $(c_t)_{t \in \mathbb N}$ a *bounded
solution* if each $c_t$ is $\mathcal F_t$-measurable, there is $B < \infty$ with $|c_t| \le B$ almost surely for every $t$, and, for every
$t \in \mathbb N$,

$$c_t = \nu\, E(c_{t+1} \mid \mathcal F_t) \quad \text{almost surely.}$$

The process $c \equiv 0$ is always a bounded solution.

1. If $|\nu| < 1$, every bounded solution satisfies $c_t = 0$ almost surely for every $t$.
2. If $|\nu| \ge 1$ and there is an $\mathcal F_1$-measurable random variable $\eta$ with $|\eta| \le K < \infty$ almost surely,
   $E(\eta \mid \mathcal F_0) = 0$ almost surely and $P(\eta \ne 0) > 0$, then for every $\lambda \in \mathbb R$ the process
   $c^\lambda_0 = 0$, $c^\lambda_t = \lambda\,\nu^{-(t-1)}\eta$ for $t \ge 1$, is a bounded solution with bound $|\lambda| K$, and
   $c^\lambda \ne c^{\lambda'}$ (that is, $P(c^\lambda_1 \ne c^{\lambda'}_1) > 0$) whenever $\lambda \ne \lambda'$. In particular there are
   infinitely many bounded solutions.

*Proof.* Three facts about conditional expectation are used, for integrable $X, Y$ and a sub-σ-field $\mathcal G$, each up to
almost-sure equality.

- (a) Linearity: $E(aX + bY \mid \mathcal G) = a\,E(X \mid \mathcal G) + b\,E(Y \mid \mathcal G)$, and $E(X \mid \mathcal G) = E(Y \mid \mathcal G)$
  when $X = Y$ almost surely. The right-hand side is $\mathcal G$-measurable and has the integrals required by the definition,
  so this follows from uniqueness.

- (b) If $X$ is $\mathcal G$-measurable, then $E(X \mid \mathcal G) = X$: $X$ itself satisfies the definition.
- (c) If $|X| \le B$ almost surely, then $|E(X \mid \mathcal G)| \le B$ almost surely. Let $Z = E(X \mid \mathcal G)$ and
  $A = \{Z > B\} \in \mathcal G$. Then $\int_A (Z - B)\,dP = \int_A (X - B)\,dP \le 0$, while $Z - B > 0$ on $A$; so $P(A) = 0$.
  Apply the same argument to $-X$.

Bounded solutions are integrable, so all the conditional expectations below exist.

1. Let $c$ be a bounded solution with bound $B$. We show by induction on $k \ge 1$ that $c_t = \nu^k E(c_{t+k} \mid \mathcal F_t)$
   almost surely for every $t$. The case $k = 1$ is the recursion. If it holds for $k$, then, by the recursion at time $t + k$
   and (a), $E(c_{t+k} \mid \mathcal F_t) = \nu\,E\big(E(c_{t+k+1} \mid \mathcal F_{t+k}) \mid \mathcal F_t\big)$, which equals
   $\nu\,E(c_{t+k+1} \mid \mathcal F_t)$ by the tower property, since $\mathcal F_t \subseteq \mathcal F_{t+k}$. Hence
   $c_t = \nu^{k+1} E(c_{t+k+1} \mid \mathcal F_t)$. By (c), $|c_t| \le |\nu|^k B$ almost surely for every $k$. Letting $k$ range
   over $\mathbb N$, which is countable, and using $|\nu|^k \to 0$, we get $c_t = 0$ almost surely.

2. Since $|\nu| \ge 1$, $\nu \ne 0$ and $|\nu^{-(t-1)}| \le 1$ for $t \ge 1$, so $|c^\lambda_t| \le |\lambda| K$ almost surely.
   $c^\lambda_0 = 0$ is $\mathcal F_0$-measurable, and $c^\lambda_t$ is $\mathcal F_t$-measurable for $t \ge 1$ because $\eta$ is
   $\mathcal F_1$-measurable and $\mathcal F_1 \subseteq \mathcal F_t$. At $t = 0$, by (a),
   $\nu\,E(c^\lambda_1 \mid \mathcal F_0) = \nu\lambda\,E(\eta \mid \mathcal F_0) = 0 = c^\lambda_0$. At $t \ge 1$, $c^\lambda_{t+1}$ is
   $\mathcal F_t$-measurable, so by (b) $\nu\,E(c^\lambda_{t+1} \mid \mathcal F_t) = \nu\lambda\,\nu^{-t}\eta = c^\lambda_t$. Finally,
   $c^\lambda_1 - c^{\lambda'}_1 = (\lambda - \lambda')\eta$, which is nonzero with positive probability when $\lambda \ne \lambda'$.

## Depends on

- [Conditional expectation given a σ-field](../conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Uniqueness of the conditional expectation](../conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Tower property of conditional expectation](../tower-property/tower-property.md)

## Sources

- Derived on this page from the definition, uniqueness and tower property of conditional expectation (linked above). In economics the condition $|\nu| < 1$ is the scalar case of the determinacy condition of O. J. Blanchard and C. M. Kahn, "The solution of linear difference models under rational expectations", *Econometrica* 48(5):1305–1311, 1980, <https://doi.org/10.2307/1912186>; that paper was not used for the statement or the proof.
