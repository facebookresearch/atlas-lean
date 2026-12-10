# Random utility models are weakly P-monotone and tremble models are P-monotone

Let $X$ be a finite set with a strict linear order $P$, let $\mathcal M$ be the set of menus $A \subseteq X$ with $|A| \ge 2$, and let $r$ be a probability distribution on $\mathcal M$. For $A \in \mathcal M$ and $a \in A$ write $k_A(a) = |\{z \in A : z \mathrel{P} a\}|$, so the $P$-best element $m(P, A)$ of $A$ has $k_A = 0$ and the $P$-worst has $k_A = |A| - 1$. Each model below defines a collection of observations $f(A, a) = r(A)\, \rho_A(a)$, $A \in \mathcal M$, $a \in A$, where $\rho_A$ is a probability distribution on $A$; $P$-monotonicity is as on the page [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md), and $f$ is *weakly $P$-monotone* if $x \mathrel{P} y$ implies

$$\sum_{A \supseteq \{x, y\}} f(A, x) \ge \sum_{A \supseteq \{x, y\}} f(A, y).$$


- *Random utility.* Let $u : X \to \mathbb R$ with $u(x) > u(y)$ whenever $x \mathrel{P} y$, and for each $A \in \mathcal M$ let $(\varepsilon_A(x))_{x \in A}$ be independent and identically distributed real random variables with an atomless distribution. Then

    $$\rho_A(a) = \Pr[u(a) + \varepsilon_A(a) > u(z) + \varepsilon_A(z) \text{ for all } z \in A \setminus \{a\}];$$

    ties have probability $0$, so $\rho_A$ is a probability distribution.

- *Trembles.* For each $A \in \mathcal M$ fix $\mu_A \in [0, \tfrac12)$. In the *perfect* version, $\rho_A(a) = 1 - \mu_A$ if $a = m(P, A)$ and $\rho_A(a) = \mu_A/(|A| - 1)$ otherwise. In the *proper* version, $\rho_A(a) = (1 - \mu_A)\mu_A^{k_A(a)}$ if $k_A(a) < |A| - 1$ and $\rho_A(a) = \mu_A^{|A| - 1}$ for the $P$-worst $a$ (with $0^0 = 1$).

**Proposition.** In each random utility model the collection $f$ is weakly $P$-monotone, and in each tremble model it is $P$-monotone.

## Depends on

- [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md)

## Proof depends on

None beyond the statement prerequisites. Fix $x \mathrel{P} y$. It suffices to show $\rho_A(x) \ge \rho_A(y)$ for every $A \in \mathcal M$ containing $x$ and $y$, and, for trembles, $\rho_{\{x, y\}}(x) > \rho_{\{x, y\}}(y)$: summing $r(A)\rho_A(x) \ge r(A)\rho_A(y)$ over $A \supseteq \{x, y\}$ gives the weak inequality, and when $r(\{x, y\}) > 0$ the term for $\{x, y\}$ is strict.

1. *Random utility, weak inequality.* Let $\tilde\varepsilon$ exchange the values of $\varepsilon_A(x)$ and $\varepsilon_A(y)$; it has the same joint distribution as $\varepsilon_A$. If $y$ wins under $\varepsilon_A$, then

    $$u(x) + \varepsilon_A(y) > u(y) + \varepsilon_A(y) > u(z) + \varepsilon_A(z)$$

    for $z \ne x, y$, and

    $$u(x) + \varepsilon_A(y) > u(y) + \varepsilon_A(y) > u(x) + \varepsilon_A(x) > u(y) + \varepsilon_A(x),$$

    so $x$ wins under $\tilde\varepsilon$. Hence

    $$\rho_A(y) \le \Pr[x \text{ wins under } \tilde\varepsilon] = \rho_A(x).$$

2. *Perfect trembles.* If $x = m(P, A)$, then

    $$\rho_A(x) = 1 - \mu_A > \tfrac12 > \mu_A \ge \mu_A/(|A| - 1) = \rho_A(y).$$

    Otherwise neither is $P$-best and $\rho_A(x) = \rho_A(y)$. For $A = \{x, y\}$ the first case applies, strictly.

3. *Proper trembles.* $k_A(x) < k_A(y)$. If $y$ is not $P$-worst,

    $$\rho_A(x) = (1 - \mu_A)\mu_A^{k_A(x)} \ge (1 - \mu_A)\mu_A^{k_A(y)} = \rho_A(y)$$

    because $0 \le \mu_A < 1$. If $y$ is $P$-worst, $k_A(x) \le |A| - 2$ and

    $$\rho_A(x) = (1 - \mu_A)\mu_A^{k_A(x)} \ge (1 - \mu_A)\mu_A^{|A| - 2} \ge \mu_A \cdot \mu_A^{|A| - 2} = \rho_A(y),$$

    using $1 - \mu_A > \mu_A$. For $A = \{x, y\}$: $\rho(x) = 1 - \mu > \mu = \rho(y)$.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section IV (random utility models with footnotes 12–13, tremble models, Proposition 1 for these two classes and its proof), pp. 1288–1291. For random utility models the page states the weak inequality of $P$-monotonicity.
    - The page takes $r$ on menus with at least two elements; one-element menus do not enter $P$-monotonicity.
