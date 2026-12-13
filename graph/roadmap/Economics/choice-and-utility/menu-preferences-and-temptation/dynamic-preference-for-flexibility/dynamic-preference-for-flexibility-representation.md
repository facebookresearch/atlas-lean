# Representation of dynamic preference for flexibility

_Setting._ For a compact metric space $Y$, $\mathcal P(Y)$ is its set of Borel probability measures with the topology of weak convergence and $\mathcal K(Y)$ the set of nonempty closed subsets of $Y$ with the Hausdorff metric; for a finite nonempty set $S = \{1, \dots, n\}$ of states, $\mathcal H(Y) = Y^S$ is the set of acts from $S$ to $Y$. Let $M$ be a finite nonempty set of consumption prizes. In Lean, the state and prize spaces are indexed by `Fin n` and `Fin k`, with $n,k>0$. The set $H$ of _state-contingent infinite-horizon consumption problems_ (S-IHCPs) is a nonempty compact metric space linearly homeomorphic to $\mathcal H(\mathcal K(\mathcal P(M \times H)))$: each $f \in H$ assigns to every state a menu $f(s) \in \mathcal K := \mathcal K(\mathcal P(M \times H))$ of lotteries over current consumption and a continuation problem. Nonempty compact menus carry the Vietoris topology, which agrees with the Hausdorff metric topology in this setting.

The infinite-horizon construction is made explicit by a baseline $b\in H$ and continuous finite-horizon truncations $\tau_d:H\to H$: $\tau_0(f)=b$, the menu $\tau_{d+1}(f)(s)$ is the image of $f(s)$ under the push-forward of lotteries by $(m,g)\mapsto(m,\tau_d(g))$, and $\tau_d(f)\to f$ as $d\to\infty$ for every $f\in H$.

For $p \in \mathcal P(M \times H)$, $p_m$ and $p_h$ are its marginals on $M$ and $H$. Menus are mixed by

$$\lambda x + (1-\lambda) y = \{\lambda p + (1-\lambda) q : p \in x, q \in y\}$$

and problems statewise; a prize $m$ and a problem $f$ also denote the degenerate lottery $(m, f)$ and the singleton menu, and $x \in \mathcal K$ also denotes the problem equal to $x$ in every state. The primitive is a preference $\succsim$ on $H$. Strict preference means $f\succsim g$ and not $g\succsim f$, and indifference means both weak comparisons. Fixing $x^* \in \mathcal K$, for $x \in \mathcal K$ and $s \in S$ let $f^x_s$ be the problem equal to $x$ at $s$ and to $x^*$ elsewhere, and $x \succsim_s y$ iff $f^x_s \succsim f^y_s$.

The axioms:

1. Statewise nontriviality: for every $s$ there are $x, y$ with $x \succ_s y$.
2. Continuous order: $\succsim$ is complete and transitive, and $\{f : f \succsim g\}$ and $\{f : g \succsim f\}$ are closed.
3. Independence: $f \succ g$ implies $\lambda f + (1-\lambda) h \succ \lambda g + (1-\lambda) h$ for $\lambda \in (0, 1)$ and $h \in H$.
4. Monotonicity: $x \cup y \succsim_s x$ for all $x, y \in \mathcal K$ and $s \in S$.
5. Separability: if $p_m = q_m$ and $p_h = q_h$, then $\{p, q\} \sim_s \{p\}$ for all $s$.
6. Aggregate stationarity: $f \succsim g$ iff $\{(m, f)\} \succsim \{(m, g)\}$ for all $m \in M$.
7. Singleton indifference to timing:

$$\{\lambda (m, f) + (1-\lambda)(m, g)\} \sim_s \{(m, \lambda f + (1-\lambda) g)\}$$

for all $\lambda \in [0, 1]$ and $s$.

8. State-contingent continuation strategic rationality: $\{(m, f)\} \succsim_s \{(m, g)\}$ implies $\{(m, f), (m, g)\} \sim_s \{(m, f)\}$ for all $m$ and $s$.
9. History independence: $\{(m, f^x_s)\} \succsim_{s'} \{(m, f^y_s)\}$ implies $\{(m, f^x_s)\} \succsim_{s''} \{(m, f^y_s)\}$ for all $x, y \in \mathcal K$, $m \in M$ and $s, s', s'' \in S$.

Let $\mathcal U = \{u \in \mathbb R^M : \sum_m u_m = 0\}$ with its Borel $\sigma$-algebra. A probability $\mu$ on $\mathcal U$ is _nice_ if the utility-vector map is Bochner integrable and $\mu u = \int_{\mathcal U} u\, d\mu(u) \in \mathcal U$ is well defined, and _nontrivial_ if $\mu(\{0\}) \ne 1$. A _DPF representation_ is a triple $((\mu_s)_{s \in S}, \Pi, \delta)$ of nice probability measures $\mu_s$ on $\mathcal U$, at least one nontrivial, a fully connected Markov transition matrix $\Pi$ on $S$ ($\Pi(s, s') > 0$ for all $s, s'$ and $\sum_{s'}\Pi(s,s')=1$ for every $s$) with stationary probability distribution $\pi$ ($\pi(s)\ge0$, $\sum_s\pi(s)=1$, and $\sum_s\pi(s)\Pi(s,s')=\pi(s')$), and $\delta \in (0, 1)$, such that $V_0(\cdot) = \sum_s V(\cdot, s)\, \pi(s)$ represents $\succsim$, where each $V(\cdot,s)$ is continuous and $V$ is defined recursively by

$$V(f, s) = \sum_{s' \in S} \Pi(s, s') \int_{\mathcal U} \max_{p \in f(s')} \big[ u(p_m) + \delta V(p_h, s') \big]\, d\mu_{s'}(u),$$

with $u(p_m)=\int_M u(m)\,dp_m(m)$ and $V(p_h, \cdot) = \int V(g, \cdot)\, dp_h(g)$. Every displayed expectation is integrable, and the maximum is attained for every problem, state, and utility vector. The representation convention is $f\succsim g$ iff $V_0(f)\ge V_0(g)$.

Two families $(\mu_s)$ and $(\mu'_s)$ are _identical up to a common scaling_ if there is $\lambda > 0$ with $\mu_s(D) = \mu'_s(\lambda D)$ for every $s$ and every measurable $D \subseteq \mathcal U$.

**Theorem.** $\succsim$ satisfies Axioms 1–9 if and only if it has a DPF representation $((\mu_s)_{s \in S}, \Pi, \delta)$. Moreover the measures $(\mu_s)_{s \in S}$ are unique up to a common scaling, and $\Pi$ and $\delta$ are unique. Uniqueness compares any two DPF representations of the same primitive preference.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- R. V. Krishna and P. Sadowski, "Dynamic preference for flexibility", *Econometrica* 82(2) (2014), 655–703, <https://doi.org/10.3982/ECTA10072>, Section 3.1 (environment; construction of $H$ in Appendix B), Section 3.2 (consumption utilities, nice measures, Definition 1 with (3.1), Proposition 2), Section 3.3 ($\succsim_s$ and Axioms 1–9) and Section 3.4 (Definition 3, Theorem 1). 660–666. The page takes the elements of $\mathcal K(Y)$ nonempty.
