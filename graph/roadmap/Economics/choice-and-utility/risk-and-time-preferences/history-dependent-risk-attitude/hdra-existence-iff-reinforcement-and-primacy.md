# History-dependent risk attitude exists iff reinforcement and primacy hold

*Lotteries.* Let $[w, b] \subset \mathbb R$ be an interval of prizes and $T \ge 2$. $\mathcal L^1$ is the set of simple lotteries on $[w, b]$ and $\mathcal L^t$ the set of simple lotteries on $\mathcal L^{t-1}$; a $t$-stage lottery is written $p^t = \langle \alpha_1, p^{t-1}_1; \dots; \alpha_m, p^{t-1}_m \rangle$ with distinct outcomes and $\alpha_j > 0$. For $x \in [w, b]$, $\delta^\ell_x$ is the $\ell$-stage lottery yielding $x$ after $\ell$ riskless stages, and $\delta^\ell_{p^t}$ similarly. For $t < \hat t$, $p^t$ is a *sublottery* of $p^{\hat t}$ if there is a sequence $(p^\ell)_{\ell = t+1}^{\hat t - 1}$ with $p^\ell$ in the support of $p^{\ell+1}$ for $\ell = t, \dots, \hat t - 1$; $p^T$ is a sublottery of itself, and $S(p^T)$ is the set of its sublotteries (each identified with the sequence of sublotteries leading to it).

*Histories.* Let $H = \{0\} \cup \bigcup_{t=1}^{T-1} \{e, d\}^t$ (sequences of elations $e$ and disappointments $d$), with $hh'$ concatenation and $h e^t$ the history $h$ followed by $t$ elations. A *history assignment* is a family $a = \{a(\cdot \mid p^T)\}_{p^T \in \mathcal L^T}$ of maps $a(\cdot \mid p^T) : S(p^T) \to H$ with $a(p^T \mid p^T) = 0$, and, for a sublottery $p^{t+1}$ with $p^t$ in its support, $a(p^t \mid p^T) \in \{a(p^{t+1} \mid p^T)\} \times \{e, d\}$ if $p^{t+1}$ is nondegenerate and $a(p^t \mid p^T) = a(p^{t+1} \mid p^T)$ if $p^{t+1}$ yields $p^t$ with probability one.

*Utilities and certainty equivalents.* $\mathcal V = \{V_h\}_{h \in H}$ is a collection of functions $V_h : \mathcal L^1 \to \mathbb R$, each continuous, monotone with respect to first-order stochastic dominance and satisfying *betweenness*: $V_h(p) = V_h(q)$ implies $V_h(\alpha p + (1-\alpha) q) = V_h(p)$ for $\alpha \in [0, 1]$. Here and below, FOSD-monotone means strictly: $V(p) > V(q)$ whenever $p$ first-order stochastically dominates $q$ and $p \ne q$. With continuity this makes $CE_h(p)$, the unique $x$ with $V_h(\delta_x) = V_h(p)$, well defined, and likewise the exogenous threshold below. The *recursive certainty equivalent* is $RCE(p \mid a, \mathcal V, p^T) = CE_{a(p \mid p^T)}(p)$ for one-stage sublotteries $p$ and, for $p^t = \langle \alpha_i, p^{t-1}_i \rangle_i$, $t = 2, \dots, T$,

$$RCE(p^t \mid a, \mathcal V, p^T) = CE_{a(p^t \mid p^T)}\big(\langle \alpha_i, RCE(p^{t-1}_i \mid a, \mathcal V, p^T) \rangle_i\big).$$

*Threshold rules.* Let $\bar H \subseteq H$ be the non-terminal histories (those in $\{0\} \cup \bigcup_{t \le T-2} \{e, d\}^t$). A *threshold rule* is a family $\tau = (\tau_h)_{h \in \bar H}$ of continuous, FOSD-monotone functions $\tau_h : \mathcal L^1 \to [w, b]$ satisfying betweenness and $\tau_h(\delta_x) = x$. It is *exogenous* if there is a function $f : \mathcal L^1 \to \mathbb R$, continuous, FOSD-monotone and satisfying betweenness, such that for every $h$ and $p$, $\tau_h(p)$ is the $x$ with $f(p) = f(\delta_x)$, and *endogenous* if $\tau_h = CE_h$. A history assignment $a$ is *internally consistent* given $\tau$ and $\mathcal V$ if for every $p^T$, every sublottery $p^{t+1} = \langle \alpha_i, p^t_i \rangle_i$ with $a(p^{t+1} \mid p^T) = h \in \bar H$, and every $p^t_j$ with $a(p^t_j \mid p^T) = he$ (respectively $hd$),

$$RCE(p^t_j \mid a, \mathcal V, p^T) \ \ge\ (<)\ \tau_h\big(\langle \alpha_1, RCE(p^t_1 \mid a, \mathcal V, p^T); \dots; \alpha_n, RCE(p^t_n \mid a, \mathcal V, p^T) \rangle\big).$$

An *HDRA representation* is a triple $(a, \mathcal V, \tau)$ with $a$ internally consistent given $\tau$ and $\mathcal V$; it assigns $p^T$ the utility $U(p^T \mid a, \mathcal V, \tau) = RCE(p^T \mid a, \mathcal V, p^T)$.

*Risk aversion rankings.* $V_h$ is *strictly more risk averse* than $V_{h'}$ ($V_h >_{RA} V_{h'}$) if for every $x \in [w, b]$ and nondegenerate $p \in \mathcal L^1$, $V_h(p) \ge V_h(\delta_x)$ implies $V_{h'}(p) > V_{h'}(\delta_x)$. $\mathcal V$ is *ranked in terms of risk aversion* if for all distinct $h, h' \in H$, $V_h >_{RA} V_{h'}$ or $V_{h'} >_{RA} V_h$. $\mathcal V$ displays the *reinforcement effect* if $V_{hd} >_{RA} V_{he}$ for all $h$, and the *primacy effect* if $V_{hde^t} >_{RA} V_{hed^t}$ for all $h$ and $t$.

**Theorem.** Let $\mathcal V$ be ranked in terms of risk aversion and $\tau$ an exogenous or endogenous threshold rule. An HDRA representation $(a, \mathcal V, \tau)$ exists (that is, some history assignment is internally consistent given $\tau$ and $\mathcal V$) if and only if $\mathcal V$ displays the reinforcement and primacy effects.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The source's proof (Appendix A) gives necessity in Lemmas 1–2 and a sufficiency algorithm for $T = 2$ in Lemmas 3–4, which it extends to general $T$; the constructions use continuity of certainty equivalents and intermediate-value choices of mixing weights.

## Sources

- D. Dillenberger and K. Rozen, "History-dependent risk attitude", *Journal of Economic Theory* 157 (2015), 445–477, <https://doi.org/10.1016/j.jet.2015.01.020>, Section 2 (Sections 2.1–2.4: multi-stage lotteries, history assignments (1), Definition 1, recursive certainty equivalent (2), threshold rules, Definition 2, exogenous and endogenous thresholds, Definition 3) and Section 3 (Definitions 4–7, Theorem 1). 450–456.
    - The page reads monotonicity with respect to first-order stochastic dominance as strict, so that certainty equivalents are unique.
    - The page reads the source's "for all $h, h'$" in Definition 5 as distinct histories.
