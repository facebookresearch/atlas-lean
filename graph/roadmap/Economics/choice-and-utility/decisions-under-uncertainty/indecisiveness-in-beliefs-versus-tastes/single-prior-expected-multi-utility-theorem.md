# Single-prior expected multi-utility theorem

*Setting.* Let $\Omega$ be a finite nonempty set of states, $X$ a compact metric space of prizes, $\Delta(X)$ the set of Borel probability measures on $X$ with the topology of weak convergence, and $C(X)$ the continuous real functions on $X$; write $E(u, p) = \int_X u\, dp$. The set of acts is $F = \Delta(X)^\Omega$, mixed statewise, with the product topology; $p 1_\Omega$ is the constant act yielding $p$. A *preference relation* is a reflexive and transitive relation $\succsim$ on $F$. For an act $f$ and $\alpha \in \Delta(\Omega)$, $f^\alpha = \big(\sum_{\omega} \alpha(\omega) f(\omega)\big) 1_\Omega$. The axioms:

- Independence: for acts $f, g, h$ and $0 < \lambda \le 1$, $f \succsim g$ implies $\lambda f + (1-\lambda) h \succsim \lambda g + (1-\lambda) h$.
- Continuity: $\succsim$ is a closed subset of $F \times F$.
- Reduction: for every act $f$ there is $\alpha_f \in \Delta(\Omega)$ with $f^{\alpha_f} \sim f$.

A *single-prior expected multi-utility representation* of $\succsim$ is a pair $(\mu, \mathcal U)$ of $\mu \in \Delta(\Omega)$ and a nonempty $\mathcal U \subseteq C(X)$ such that $f \succsim g$ iff

$$\sum_\omega \mu(\omega) E(u, f(\omega)) \ge \sum_\omega \mu(\omega) E(u, g(\omega))$$

for every $u \in \mathcal U$.

**Theorem.** A preference relation on $F$ satisfies independence, continuity and reduction if and only if it admits a single-prior expected multi-utility representation.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- E. A. Ok, P. Ortoleva and G. Riella, "Incomplete preferences under uncertainty: indecisiveness in beliefs versus tastes", *Econometrica* 80(4) (2012), 1791–1808, <https://doi.org/10.3982/ECTA8040>, Section 2 (states, prizes, lotteries and their metric, $C(X)$, acts, preference relations as preorders, the Independence and Continuity Axioms with footnote 2), Section 3.2 (the definition of a single-prior expected multi-utility representation, the notation $f^\alpha$, the Reduction Axiom, Theorem 1). The source states continuity as closedness of $\succsim$ in $F \times F$ through convergent sequences (footnote 2); the page reads $F$ with its product topology.
