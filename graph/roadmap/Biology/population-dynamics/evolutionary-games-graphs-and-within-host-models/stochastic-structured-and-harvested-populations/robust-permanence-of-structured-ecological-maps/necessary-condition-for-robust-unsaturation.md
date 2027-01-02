# Necessary condition for robust unsaturation

This page concerns a partial converse for compact invariant sets in the extinction set of discrete-time models of interacting structured populations. It asks which signs of the long-term growth rates of the species missing from an invariant measure on such a set prevent the set from staying unsaturated under all small perturbations of the model.

**Model.** $m$ interacting species, species $i$ structured into $n_i$ classes (ages, stages or patches), $n = \sum_i n_i$. With row vectors $X^i_t \in \mathbb{R}_+^{n_i}$ and $X_t = (X^1_t, \dots, X^m_t)$,

$$
X^i_{t+1} = X^i_t A_i(X_t), \qquad \text{i.e.}\quad X_{t+1} = X_t A(X_t),\quad A = \operatorname{diag}(A_1, \dots, A_m),
$$

under: (H1) each $X \mapsto A_i(X)$ is continuous into nonnegative $n_i \times n_i$ matrices; (H2) each $A_i(X)$ has the fixed zero pattern of a primitive matrix $P_i$; (H3) dissipativity: there is a compact $S_A$ that every orbit eventually enters. Write $\Phi_A(x) = xA(x)$, $\Phi_A^t$ for its $t$-fold composition, $\|x^i\| = \sum_j x^{ij}$, and $S_0 = \{x : \prod_i \|x^i\| = 0\}$ for the extinction set. $\Phi_A$ is $C^2$ if it is twice continuously differentiable.

**Invariant sets and measures.** A compact set $M$ is *invariant* if $\Phi_A(M) = M$. It is *isolated* (in $\mathbb{R}_+^n$, or for $\Phi_A$ restricted to $S_0$) if it has a compact neighborhood $N$ in that space, an isolating neighborhood, in which $M$ is the largest invariant set. A Borel probability measure $\mu$ on $\mathbb{R}_+^n$ is *$\Phi_A$-invariant* if $\mu(B) = \mu(\Phi_A^{-1}(B))$ for every Borel set $B$. It is *ergodic* if it is not a combination $\alpha\mu_1 + (1-\alpha)\mu_2$, with $0 < \alpha < 1$, of two distinct invariant probability measures $\mu_1, \mu_2$. The measure $\mu$ is *supported on* $M$ if $\mu(M) = 1$. Its support $\operatorname{supp}\mu$ is the smallest closed set of full $\mu$-measure. Species $i$ is *absent from* $\operatorname{supp}\mu$ if $\|x^i\| = 0$ for all $x \in \operatorname{supp}\mu$, that is, for $\mu$-almost every $x$.

**Growth rates.** For $X_0 = x$ let $r_i(x) = \limsup_{t\to\infty} \frac1t \log \|A_i(X_0) A_i(X_1) \cdots A_i(X_{t-1})\|$. For a $\Phi_A$-invariant probability $\mu$ the limit exists $\mu$-a.e. (subadditive ergodic theorem) and $r_i(\mu) = \int r_i\, d\mu$.

**Perturbations.** Write $N_\delta(S_A)$ for the set of points at distance at most $\delta$ from $S_A$. A $\delta$-perturbation is a model $X_{t+1} = X_t A^\delta(X_t)$ satisfying (H1)–(H3) with $S_{A^\delta} \subset N_\delta(S_A)$ and $\|A(x) - A^\delta(x)\| \le \delta$ on $N_1(S_A)$. Its map is $\Phi_{A^\delta}(x) = xA^\delta(x)$. The $\omega$-limit set of $x$ for a map $\Phi$ is the set of points $y$ with $\Phi^{t_k}(x) \to y$ for some times $t_k \uparrow \infty$. For sufficiently small $\delta$, an isolating neighborhood $N$ of a compact isolated invariant set $M$ of $\Phi_A$ is also an isolating neighborhood of a compact invariant set $M(\delta)$ of $\Phi_{A^\delta}$, called the *continuation* of $M$. A compact $M \subset S_0$ is *unsaturated* if it is isolated in $\mathbb{R}_+^n$ and its stable set $W^s(M) = \{x : \omega(x) \subset M\}$, with $\omega$-limits for $\Phi_A$, lies in $S_0$; it is *robustly unsaturated* if its continuations under all sufficiently small perturbations are unsaturated.

**Proposition.** Let $M$ be a compact isolated invariant set of $\Phi_A$ restricted to $S_0$. If $\Phi_A$ is $C^2$ and some ergodic $\mu$ supported on $M$ has $r_i(\mu) \le 0$ for every species $i$ absent from $\operatorname{supp}\mu$, then $M$ is not robustly unsaturated: for every $\delta > 0$ there are a $\delta$-perturbation and a point $x\in S_{A^\delta}\setminus S_0$ whose $\omega$-limit set for that perturbation lies in $M$.

## Sources

- G. Roth, P. L. Salceanu, S. J. Schreiber, "Robust permanence for ecological maps", arXiv:1603.05004 (2016): Section 2 (model (5), H1–H3, δ-perturbations, Definitions 2.1–2.2), Section 3.1 (growth rates, Definition 3.1), Proposition 3.4. <https://doi.org/10.48550/arXiv.1603.05004> Published version: SIAM Journal on Mathematical Analysis 49.5 (2017): 3527-3549, <https://doi.org/10.1137/16M1066440>.
