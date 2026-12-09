# Polynomial relaxation time of a Gibbs sampler for RNA plane trees

**Model.** Represent the branching structure of an RNA secondary structure by a plane (rooted, ordered) tree $t$ with $n$ edges. Let $d_0(t)$ be its number of leaves and $d_1(t)$ its number of non-root nodes of down-degree $1$. A simplified nearest-neighbor thermodynamic model assigns the energy $E(t) = \alpha\, d_0(t) + \beta\, d_1(t)$ with fixed real parameters $\alpha, \beta$, and the Gibbs distribution $\pi(t) = e^{-E(t)}/Z$ on the $C_n$ (Catalan) plane trees. Deutsch's bijection $\Phi$ maps plane trees with $n$ edges to 2-Motzkin paths of length $m = n-1$: words in $\{U,H,I,D\}$ in which no prefix has more $D$'s than $U$'s and the total numbers of $U$'s and $D$'s are equal. It satisfies $|x|_I = d_1(t)$ and $|x|_U + |x|_H + 1 = d_0(t)$ for $x = \Phi(t)$, so the Gibbs law transfers to 2-Motzkin paths with $E(x) = \alpha(|x|_U + |x|_H + 1) + \beta |x|_I$.

**Chain.** Write $\Omega_m$ for the set of 2-Motzkin paths of length $m$ and $\pi(x) = e^{-E(x)}/Z$ for the Gibbs law on $\Omega_m$, with $Z = \sum_{y \in \Omega_m} e^{-E(y)}$. One step of $\mathcal{M}$ from $x \in \Omega_m$ chooses one of the following four moves, each with probability $1/4$. Each move proposes a word $y$; if $y$ is a 2-Motzkin path, the step goes to $y$ with probability $1/2$, and otherwise it stays at $x$:

1. Choose $i \in \{1, \dots, m-1\}$ uniformly. If $x(i)x(i+1)$ is $UD$ or $HH$, propose $x$ with this pair replaced by $UD$ or by $HH$, with probabilities $1/(1+e^{-\alpha})$ and $e^{-\alpha}/(1+e^{-\alpha})$; otherwise propose $x$.
2. Choose $i \in \{1, \dots, m\}$ uniformly. If $x(i)$ is $H$ or $I$, propose $x$ with $x(i)$ replaced by $H$ or by $I$, with probabilities $e^{-\alpha}/(e^{-\alpha}+e^{-\beta})$ and $e^{-\beta}/(e^{-\alpha}+e^{-\beta})$; otherwise propose $x$.
3. Choose $i$ and $j$ in $\{1, \dots, m\}$ independently and uniformly. If $x(i)$ and $x(j)$ are both in $\{U, D\}$, propose $x$ with these two symbols swapped; otherwise propose $x$.
4. Choose $i \in \{1, \dots, m-1\}$ uniformly. If one of $x(i), x(i+1)$ is in $\{U, D\}$ and the other in $\{H, I\}$, propose $x$ with these two symbols transposed; otherwise propose $x$.

For $m \le 1$ there is no $i$ in moves 1 and 4, which then leave $x$ unchanged.

Write $P_m$ for the transition matrix of $\mathcal{M}$ on $\Omega_m$; $\mathrm{Gap}(P_m) = \inf\{\mathcal{E}(f, f)/\mathrm{Var}_\pi(f) : \mathrm{Var}_\pi(f) \neq 0\}$, where $\mathcal{E}(f, f) = \frac12 \sum_{x, y} \pi(x) P_m(x, y) (f(x) - f(y))^2$ and $\mathrm{Var}_\pi(f) = \frac12 \sum_{x, y} (f(x) - f(y))^2 \pi(x) \pi(y)$, and $\inf \emptyset = 0$; $\tau_{\mathrm{rel}}(m) = \mathrm{Gap}(P_m)^{-1}$, with $0^{-1} = 0$; $\pi_{\min} = \min_{x \in \Omega_m} \pi(x)$; and, for $\varepsilon > 0$, $\tau(\varepsilon)$ for the least $t \in \mathbb{N}$ such that $\frac12 \sum_{y} |P_m^s(x, y) - \pi(y)| \le \varepsilon$ for every $s \ge t$ and every $x \in \Omega_m$, and $0$ if there is none.

**Theorem.** Fix $\alpha, \beta \in \mathbb{R}$.

1. For every $m$, $|\Omega_m| \le 4^m$ and $\pi(x) \ge e^{-2(|\alpha| + |\beta|) m}/|\Omega_m|$ for every $x \in \Omega_m$.
2. For every $m$, $P_m$ has nonnegative entries and rows summing to $1$, $P_m(x, x) \ge 1/2$ for every $x$, for all $x, y$ some power has $P_m^t(x, y) > 0$, and $\pi(x) P_m(x, y) = \pi(y) P_m(y, x)$ and $\sum_{x} \pi(x) P_m(x, y) = \pi(y)$ for all $x, y$.
3. $\tau_{\mathrm{rel}}(m) = O(m^7)$ as $m \to \infty$.
4. There is $C > 0$ such that, for every $m \ge 1$: $\mathrm{Gap}(P_m) > 0$, $\tau_{\mathrm{rel}}(m) \le C m^7$, and, for every $0 < \varepsilon < 1$, some $t$ has the property defining $\tau(\varepsilon)$, $\tau(\varepsilon) \le \lceil \tau_{\mathrm{rel}}(m) \log(1/(\pi_{\min}\varepsilon)) \rceil$ and $\tau(\varepsilon) \le \lceil C m^7 ((2(|\alpha| + |\beta|) + \log 4) m + \log(1/\varepsilon)) \rceil$.

## Expansion

The proof bounds the spectral gap through four nested decompositions. The decomposition theorems used are Martin–Randall, $\mathrm{Gap}(P) \ge \tfrac12 \mathrm{Gap}(\bar P)\min_i \mathrm{Gap}(P_i)$, and Hermon–Salez, $\mathrm{Gap}(P) \ge \min\{\chi\, \mathrm{Gap}(\bar P), \min_i \mathrm{Gap}(P_i)\}$.

1. Split the state space by the number $k$ of $U$'s. The projection chain is a birth–death chain on $k$ with log-concave weights and has relaxation time $O(m^4)$ (Lemma 4.1).
2. Split by the pattern of $H$ and $I$ symbols. A coupling shows the projection mixes in $O(m\log m)$ (Lemma 4.2).
3. Split by the Dyck-path skeleton of $U$/$D$ steps. Comparison with the mountain–valley chain on Dyck paths gives relaxation time $O(m^2)$ (Lemma 4.3).
4. The innermost restrictions are isomorphic to adjacent transpositions on binary strings, with relaxation time $O(m^3)$ (Lemma 4.4).

Combining the four levels gives Theorem 4.5. The chain is a practical sampler for exploring how RNA branching statistics (numbers of hairpins and helix-continuing nodes) depend on the energy parameters.

## Sources

- A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary Structure under the Nearest Neighbor Thermodynamic Model", arXiv:2004.01089 (2020), <https://doi.org/10.48550/arXiv.2004.01089>. Section 2 (plane trees, Deutsch's bijection), Section 3 (the chain), Theorems 2.4–2.5 (decomposition theorems), Lemmas 4.1–4.4, Theorem 4.5 (main mixing result). Published version: A. Kirkpatrick, K. Patton, P. Tetali, C. Mitchell, "Markov chain-based sampling for exploring RNA secondary structure under the nearest neighbor thermodynamic model and extended applications", Mathematical and Computational Applications 25 (2020) 67, <https://doi.org/10.3390/mca25040067>.
