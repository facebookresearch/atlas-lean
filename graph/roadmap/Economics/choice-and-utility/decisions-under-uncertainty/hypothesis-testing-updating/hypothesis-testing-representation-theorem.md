# Axiomatization of hypothesis-testing updating

*Setting.* Let $\Omega$ be a finite nonempty set of states, $\Sigma$ the set of its nonempty subsets (events), $\Delta(\Omega)$ the set of probabilities on $\Omega$ and $\Delta(\Delta(\Omega))$ the set of Borel probabilities on $\Delta(\Omega)$. Let $X$ be a nonempty convex subset of a real vector space and $\mathcal F = X^\Omega$ the set of acts, mixed statewise, with consequences identified with constant acts; $fAg$ equals $f$ on $A$ and $g$ off $A$. The primitive is a family $\{\succsim_A\}_{A \in \Sigma}$ of complete, transitive and nondegenerate preferences on $\mathcal F$ ($\succsim_A$ is the preference after learning that the state lies in $A$). An event $B$ is $\succsim$-*null* if $fBg \sim g$ for all acts $f, g$. For $\pi \in \Delta(\Omega)$ with $\pi(A) > 0$, $BU(\pi, A)(B) = \pi(A \cap B)/\pi(A)$; for $\rho \in \Delta(\Delta(\Omega))$ with finite support and positive evidence $\int \pi'(A)\, \rho(d\pi') > 0$, $BU(\rho, A)(\pi) = \pi(A)\rho(\pi) / \int \pi'(A)\, \rho(d\pi')$.

The axioms, for all $A \in \Sigma$ and acts $f, g, h$:

- WbP: (i) $\{\alpha \in [0,1] : \alpha f + (1-\alpha) g \succsim_A h\}$ and $\{\alpha \in [0,1] : h \succsim_A \alpha f + (1-\alpha) g\}$ are closed; (ii) for $\alpha \in (0,1)$, $f \succsim_A g$ iff $\alpha f + (1-\alpha) h \succsim_A \alpha g + (1-\alpha) h$; (iii) $f(\omega) \succsim_A g(\omega)$ for all $\omega$ implies $f \succsim_A g$; (iv) for consequences $x, y$, $x \succsim_A y$ iff $x \succsim_\Omega y$.
- Consequentialism: if $f(\omega) = g(\omega)$ for all $\omega \in A$, then $f \sim_A g$.
- Dynamic coherence: for $n \ge 0$ and events $A_0, \dots, A_n$, if $\Omega \setminus A_{i+1}$ is $\succsim_{A_i}$-null for $i = 0, \dots, n-1$ and $\Omega \setminus A_0$ is $\succsim_{A_n}$-null, then $\succsim_{A_0} = \succsim_{A_n}$.
- Dynamic consistency: for $A$ not $\succsim_\Omega$-null, $f \succsim_A g$ iff $fAg \succsim_\Omega g$.

A *hypothesis-testing representation* is a triple $(u, \rho, \epsilon)$ of a nonconstant $u : X \to \mathbb R$ with $u(\alpha x + (1-\alpha) y) = \alpha u(x) + (1-\alpha) u(y)$ for $\alpha \in [0,1]$, a finitely supported $\rho \in \Delta(\Delta(\Omega))$ and $\epsilon \in [0, 1)$ such that for every $A \in \Sigma$ there is $\pi_A \in \Delta(\Omega)$ with: (i) $f \succsim_A g$ iff

$$\sum_\omega \pi_A(\omega) u(f(\omega)) \ge \sum_\omega \pi_A(\omega) u(g(\omega));$$

(ii) $\{\pi_\Omega\} = \arg\max_\pi \rho(\pi)$; (iii) $\pi_A = BU(\pi_\Omega, A)$ if $\pi_\Omega(A) > \epsilon$; otherwise $\rho$ gives $A$ positive evidence, $BU(\rho, A)$ has a unique maximizer $\pi_A^*$, $\pi_A^*(A) > 0$ and $\pi_A = BU(\pi_A^*, A)$. It is *minimal* if no $\epsilon' \in [0, 1)$ with $\epsilon' < \epsilon$ makes $(u, \rho, \epsilon')$ a hypothesis-testing representation of the same family.

**Theorem.** A family $\{\succsim_A\}_{A \in \Sigma}$ satisfies WbP, consequentialism and dynamic coherence if and only if it admits a minimal hypothesis-testing representation $(u, \rho, \epsilon)$. Moreover, for every minimal hypothesis-testing representation $(u, \rho, \epsilon)$ of such a family, $\epsilon = 0$ if and only if the family also satisfies dynamic consistency.

## Sources

- P. Ortoleva, "Modeling the change of paradigm: non-Bayesian reactions to unexpected news", *American Economic Review* 102(6) (2012), 2410–2436, <https://doi.org/10.1257/aer.102.6.2410>, Section II.A (states, consequences, events, beliefs and beliefs over beliefs, acts, the primitive family with footnote 9, Definition 1 null events), Section II.B (Axioms 1–4), Section III.A (Bayesian updates (1)–(2), Definition 2) and Section III.B (Definition 3, Theorem 1).
