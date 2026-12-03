# Neural-network stopping decisions approximate optimal decisions

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), fix $n \in \{0, 1, \dots, N - 1\}$ and a stopping time
$\tau_{n+1} \in \mathcal T_{n+1}$, and write $G = g(\tau_{n+1}, X_{\tau_{n+1}})$. For positive integers $I \ge 2$ and $q_1, \dots, q_{I-1}$, a *network decision* is a function

$$
f_\theta = \mathbf 1_{[0,\infty)} \circ a_I \circ \phi_{q_{I-1}} \circ a_{I-1} \circ \cdots \circ \phi_{q_1} \circ a_1 : \mathbb{R}^d \to \{0, 1\},
$$

where $a_1 : \mathbb{R}^d \to \mathbb{R}^{q_1}$, $a_i : \mathbb{R}^{q_{i-1}} \to \mathbb{R}^{q_i}$ for
$2 \le i \le I - 1$ and $a_I : \mathbb{R}^{q_{I-1}} \to \mathbb{R}$ are affine maps whose coefficients form the parameter $\theta$, and $\phi_j(y_1, \dots, y_j) = (y_1^+, \dots, y_j^+)$ is the
componentwise rectified linear unit. Then for every $I \ge 2$ and $\varepsilon > 0$ there are positive integers $q_1, \dots, q_{I-1}$ such that

$$
\sup_\theta E\bigl[g(n, X_n)f_\theta(X_n) + G\bigl(1 - f_\theta(X_n)\bigr)\bigr] \ge \sup_f E\bigl[g(n, X_n)f(X_n) + G\bigl(1 - f(X_n)\bigr)\bigr] - \varepsilon,
$$

the supremum on the right being over all measurable $f : \mathbb{R}^d \to \{0, 1\}$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)

## Proof depends on

- [Finite measures on Polish spaces are inner regular](../../../../MeasureTheory/measures/regular-measures/inner-regularity-of-finite-measures-on-polish-spaces/inner-regular-compact-closed-of-finite.md)
- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md)

The proof follows the source, with the two limit steps carried out through the measure below. For a Borel set $B$ put
$J(B) = E[g(n, X_n)\mathbf 1_B(X_n) + G\mathbf 1_{B^c}(X_n)]$ $= E\,G + E[(g(n, X_n) - G)\mathbf 1_B(X_n)]$, and let $\mu(B) = E[|g(n, X_n) - G|\,\mathbf 1_B(X_n)]$, a finite Borel measure on
$\mathbb{R}^d$ by integrability; then $|J(B) - J(B')| \le \mu(B \triangle B')$, and the right side of the display is $\sup_B J(B)$. Fix $\varepsilon > 0$.
(i) Choose a Borel $A$ with $J(A)$ within $\varepsilon/4$ of the supremum. (ii) By inner regularity of $\mu$ there is a compact $K \subseteq A$ with
$\mu(A \setminus K) \le \varepsilon/4$. (iii) If $K = \emptyset$, the decision $f \equiv 0$ (all coefficients zero except the offset $-1$ of $a_I$) already has $J(\emptyset) = J(K)$. Otherwise let
$\rho_K$ be the Euclidean distance to $K$. The level sets $\{\rho_K = r\}$, $r > 0$, are disjoint and $\mu$ is finite, so $\mu(\{\rho_K = r\}) > 0$ for at most countably
many $r$; and the closed sets $\{\rho_K \le r\}$ decrease to $K$ as $r \downarrow 0$, so by continuity from above there is $r_0 > 0$ with $\mu(\{\rho_K \le r\} \setminus K) \le \varepsilon/4$ for
$r \le r_0$. Fix $r \in (0, r_0]$ with $\mu(\{\rho_K = r\}) = 0$, and put $k = \max(1 - \rho_K/r, -1)$, a continuous function, and $B = \{k \ge 0\} = \{\rho_K \le r\}$. As $K \subseteq A \cap B$,
$\mu(A \triangle B) \le \mu(A \setminus K) + \mu(B \setminus K)$ $\le \varepsilon/2$. (iv) Choose $R$ with $\mu(\{|x| > R\}) \le \varepsilon/8$. For $0 < \delta < 1$ the open sets
$\{|k| < \delta\} = \{(1 - \delta)r < \rho_K < (1 + \delta)r\}$ decrease, as $\delta \downarrow 0$, to the level set $\{\rho_K = r\}$, which is $\mu$-null, so $\mu(\{|k| < \delta\}) \le \varepsilon/8$ for
some $\delta$. The rectified linear unit is continuous and not a polynomial, so the universal approximation theorem gives
$h(x) = \sum_{i=1}^m c_i(\langle w_i, x\rangle + b_i)^+$ with $|h - k| < \delta$ on $\{|x| \le R\}$; then $\{h \ge 0\} \triangle B \subseteq \{|k| < \delta\} \cup \{|x| > R\}$, so
$\mu(\{h \ge 0\} \triangle B) \le \varepsilon/4$. Altogether $\mu(\{h \ge 0\} \triangle A) \le 3\varepsilon/4$ and $J(\{h \ge 0\}) \ge \sup_B J(B) - \varepsilon$. (v) $\mathbf 1_{[0,\infty)} \circ h$ is a network decision of depth $I$: since
$c(y)^+ = \operatorname{sign}(c)\,(|c|y)^+$, take $q_1 = \cdots = q_{I-1} = \max(m, 1)$, let $a_1$ have rows $|c_i|w_i$ and offsets $|c_i|b_i$ (zero rows for padding), let $a_2, \dots, a_{I-1}$ be the
identity (the rectified linear unit fixes the nonnegative outputs of the previous layer), and let $a_I(y) = \sum_i\operatorname{sign}(c_i)y_i$. Elementary properties of
measures are used without pages.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 2.2, the network form (8) and Proposition 4 with its proof. The proof cites Theorem 1 of Leshno, Lin, Pinkus and Schocken (Neural Networks 6 (1993)) for the universal approximation step.
