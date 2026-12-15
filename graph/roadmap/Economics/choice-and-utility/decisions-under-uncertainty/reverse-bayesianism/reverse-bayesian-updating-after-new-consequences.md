# Discovering new consequences: reverse Bayesian updating

*Setting.* Let $F$ be a nonempty finite set of feasible acts and $C$ a nonempty finite set of consequences. The *conceivable state space* is $C^F$, the set of functions $s : F \to C$ (state $s$ says which consequence each feasible act yields). $\Delta(C)$ is the set of lotteries on $C$; for $C \subset C'$ a lottery on $C$ is a lottery on $C'$ with zero mass off $C$, and $p$ also denotes the constant act. The set of *conceivable acts* is $\hat F = \{f : C^F \to \Delta(C)\}$, mixed statewise by $(\alpha f + (1-\alpha) g)(s) = \alpha f(s) + (1-\alpha) g(s)$. When a new consequence is discovered, $C$ grows to a finite set $C' \supsetneq C$, $F^*$ denotes the feasible acts with ranges extended to $C'$, and the conceivable acts become $\hat F^* = \{f : (C')^{F^*} \to \Delta(C')\}$.

A decision maker has a preference $\succsim_{\hat F}$ on $\hat F$. For $f \in \hat F$, $p \in \Delta(C)$ and a state $s$ (an event $E$), $f_{-s}p$ ($f_{-E}p$) is $f$ with its value at $s$ (on $E$) replaced by $p$. Write $\succ_{\hat F}$ and $\sim_{\hat F}$ for the strict and indifference parts of $\succsim_{\hat F}$. An event $E \subseteq C^F$ is *null* if $f_{-E}p \sim_{\hat F} f_{-E}q$ for all $f \in \hat F$ and $p, q \in \Delta(C)$, and a state $s$ is *null* if the event $\{s\}$ is null; the *feasible state space* $S(F, C)$ is the set of nonnull states, and $S(F^*, C')$ is that of $\succsim_{\hat F^*}$.

The axioms, for each set of conceivable acts $\hat F$:

- (A.1) Weak order: $\succsim_{\hat F}$ is complete and transitive.
- (A.2) Archimedean: if $f \succ_{\hat F} g \succ_{\hat F} h$, then

    $$\alpha f + (1-\alpha) h \succ_{\hat F} g \succ_{\hat F} \beta f + (1-\beta) h$$

    for some $\alpha, \beta \in (0, 1)$.

- (A.3) Independence: for $\alpha \in (0, 1]$, $f \succsim_{\hat F} g$ iff $\alpha f + (1-\alpha) h \succsim_{\hat F} \alpha g + (1-\alpha) h$.
- (A.4) Monotonicity: for $f \in \hat F$, $p, q \in \Delta(C)$ and nonnull $E \subseteq C^F$, $f_{-E}p \succsim_{\hat F} f_{-E}q$ iff $p \succsim_{\hat F} q$.
- (A.5) Nontriviality: $\succ_{\hat F} \ne \emptyset$.
- (A.6) Invariant risk preferences: for $p, q \in \Delta(C \cap C')$, $p \succsim_{\hat F} q$ iff $p \succsim_{\hat F^*} q$.
- (A.7) Awareness consistency: if $S(F, C) \subseteq S(F^*, C')$, $f, g \in \hat F$, $f', g' \in \hat F^*$ with $f' = f$ and $g' = g$ on $S(F, C)$ and $f' = g'$ on $S(F^*, C') \setminus S(F, C)$, then $f \succsim_{\hat F} g$ iff $f' \succsim_{\hat F^*} g'$.

**Theorem.** Let $\succsim_{\hat F}$ and $\succsim_{\hat F^*}$ be binary relations on $\hat F$ and on its expansion $\hat F^*$ by new consequences, where $C'$ has a consequence not in $C$ and every feasible state of $\succsim_{\hat F}$, lifted to $(C')^{F^*}$, is feasible for $\succsim_{\hat F^*}$, that is, $S(F, C) \subseteq S(F^*, C')$. The following are equivalent:

1. each relation satisfies (A.1)–(A.5), and jointly they satisfy (A.6) and (A.7);
2. there are nonconstant affine functions $U$ on $\Delta(C)$ and $U^*$ on $\Delta(C')$ and probability measures $\pi_{\hat F}$ on $C^F$ and $\pi_{\hat F^*}$ on $(C')^{F^*}$ such that

    $$f \succsim_{\hat F} g \iff \sum_{s \in C^F} U(f(s))\, \pi_{\hat F}(s) \ge \sum_{s \in C^F} U(g(s))\, \pi_{\hat F}(s) \quad (f, g \in \hat F),$$

    $$f' \succsim_{\hat F^*} g' \iff \sum_{s \in (C')^{F^*}} U^*(f'(s))\, \pi_{\hat F^*}(s) \ge \sum_{s \in (C')^{F^*}} U^*(g'(s))\, \pi_{\hat F^*}(s) \quad (f', g' \in \hat F^*).$$

    $U^*(p) = U(p)$ for $p \in \Delta(C)$; $U$ and $U^*$ are unique up to positive affine transformations and $\pi_{\hat F}$ and $\pi_{\hat F^*}$ are unique, among such representations of $\succsim_{\hat F}$ and of $\succsim_{\hat F^*}$; $\pi_{\hat F}(S(F, C)) = \pi_{\hat F^*}(S(F^*, C')) = 1$; and

    $$\frac{\pi_{\hat F}(s)}{\pi_{\hat F}(s')} = \frac{\pi_{\hat F^*}(s)}{\pi_{\hat F^*}(s')} \quad \text{for all } s, s' \in S(F, C).$$

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites.

## Sources

- E. Karni and M.-L. Vierø, "“Reverse Bayesianism”: a choice-based theory of growing awareness", *American Economic Review* 103(7) (2013), 2790–2810, <https://doi.org/10.1257/aer.103.7.2790>, Section II (conceivable states and acts, (1)–(2)), Section II.B (null states and the feasible state space), Section III (Axioms A.1–A.6) and Section IV.A (Axiom A.7, Theorem 1, equations (4)–(6)). 2796–2802; Appendix A (proof of Theorem 1, pp. 2806–2807). The page states Theorem 1 for an expansion $\hat F^*$ by new consequences $C' \supset C$ with $S(F^*, C') \supseteq S(F, C)$, the setting of the source's proof. The source writes $U(p) = U^*(p)$; its proof obtains $U^*$ as an extension of $U$ after rescaling ($u_{\hat F^*} = b u_{\hat F} + a$, then $u_{\hat F} = u$), which is the normalization the page names.
