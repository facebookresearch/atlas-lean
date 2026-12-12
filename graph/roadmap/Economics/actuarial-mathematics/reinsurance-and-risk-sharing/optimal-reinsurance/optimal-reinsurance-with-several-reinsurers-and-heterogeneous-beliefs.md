# Optimal reinsurance with several reinsurers and heterogeneous beliefs

Let $(S, \Sigma)$ be a measurable space and $X : S \to [0, \infty)$ with $\Sigma = \sigma(X)$. Let $n \ge 1$, let $P, Q_1, \dots, Q_n$ be probability measures on $(S, \Sigma)$, let $\mu = \frac{1}{n+1}(P + \sum_{i=1}^n Q_i)$, and assume $X$ is $\mu$-integrable; let $M = \operatorname{ess\,sup} X = \inf\{a \in [0,\infty] : \mu(X > a) = 0\}$, allowing $M = \infty$. A distortion function is a nondecreasing $T : [0, 1] \to [0, 1]$ with $T(0) = 0$ and $T(1) = 1$. For distortion functions $T_0, T_1, \dots, T_n$ and $\theta_1, \dots, \theta_n \ge 0$, put

$$
\rho_P(Y) = \int_0^\infty T_0(P(Y > z))\, dz, \qquad
\pi_i(Y) = (1 + \theta_i) \int_0^\infty T_i(Q_i(Y > z))\, dz,
$$

and assume $\rho_P(X) < \infty$. Survival integrals and premiums take values in $[0,\infty]$, and $\rho_P$ is also evaluated on nonnegative extended random variables.

Let $\mathcal F$ be the set of total functions $f : \mathbb R \to \mathbb R$ whose restrictions map $[0,M)$ into $[0,M)$, with $f(0)=0$, continuous on $\{x \in \mathbb R : 0 \le x \le M\}$ and absolutely continuous on every $[0,x]$ for $x \in [0,M)$, such that $0 \le f(X) \le X$ almost surely under $\mu$ and $f$ is differentiable with $0 \le f'(z) \le 1$ for Lebesgue-almost every $z \in [0,M)$. At a finite endpoint, $f(X)$ uses this continuous extension when $X=M$. Consider

$$
\inf\Bigl\{\rho_P\Bigl(\Bigl(X-\sum_{i=1}^n f_i(X)\Bigr)_+
+\sum_{i=1}^n \pi_i(f_i(X))\Bigr) :
f_1,\dots,f_n\in\mathcal F,\ \sum_{i=1}^n f_i\in\mathcal F\Bigr\}.
$$

Here $(u)_+=\max(u,0)$ and premiums are added in $[0,\infty]$.

Let $\upsilon(B) = \min_{1 \le i \le n} (1 + \theta_i) T_i(Q_i(B))$ for $B \in \Sigma$, and let $I(z)$ be the set of $j$ minimizing $(1 + \theta_j) T_j(Q_j(X > z))$. Then an individually and aggregately admissible allocation $(f_1, \dots, f_n)$ attains the infimum if and only if $f_i(x) = \int_0^x h_i(z)\, dz$ for $x \in [0, M)$, where the functions $h_i$ and $\varphi$ are almost everywhere measurable for Lebesgue measure on $[0,M)$ and, for almost every $z \in [0, M)$, $h_i(z) = \gamma_i(z) \in [0, 1]$ if $i \in I(z)$, $h_i(z) = 0$ otherwise, and $\sum_{i=1}^n h_i(z)$ equals $1$ if $\upsilon(X > z) < T_0(P(X > z))$, equals some $\varphi(z) \in [0, 1]$ if $\upsilon(X > z) = T_0(P(X > z))$, and equals $0$ if $\upsilon(X > z) > T_0(P(X > z))$.

## Expansion

Statement prerequisites:

None. The statement defines the problem in full.

Proof prerequisites:

No proof is written here yet.

## Sources

- T. J. Boonen and M. Ghossoub, "Optimal reinsurance with multiple reinsurers: distortion risk measures, distortion premium principles, and heterogeneous beliefs", *Insurance: Mathematics and Economics* 101:23–37, 2021, <https://doi.org/10.1016/j.insmatheco.2020.06.008>, Section 2, (1)–(2); Section 3, (4)–(6), (8)–(9) and Theorem 3.1.
