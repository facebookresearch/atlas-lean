# Hard-evidence characterization of evidence monotonicity

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. A social choice function $f$ is [evidence-monotonic](../implementation-with-evidence/evidence-monotonicity.md) if and only if there is $e^* : \Theta \to E$ with $e^*(\theta) \in E^\ell(\theta)$ for every $\theta$ such that for all $\theta, \theta'$, if $(*)$: for all $i$ and $a$, $u_i(f(\theta), \theta) \ge u_i(a, \theta)$ implies $u_i(f(\theta), \theta') \ge u_i(a, \theta')$, and $(**)$: $e^*(\theta) \in E^\ell(\theta')$ and, for every $i$, $E^\ell_i(\theta') \subseteq E^\ell_i(\theta)$ or $f(\theta) \in \arg\max_a u_i(a, \theta')$, then $f(\theta) = f(\theta')$. Condition $(*)$ is the hypothesis of Maskin monotonicity, and $(**)$ says that evidence cannot separate the two states in a way that some player can be rewarded for.

## Proof sketch

It suffices to show that, for $e^*(\theta) \in E^\ell(\theta)$, the hypothesis of part (ii) of evidence monotonicity for $(\theta, \theta')$ is equivalent to $(*)$ and $(**)$. Its second part is equivalent to: for every $i$, if $E^\ell_i(\theta') \not\subseteq E^\ell_i(\theta)$, then $f(\theta)$ maximizes $u_i(\cdot, \theta')$. *Hypothesis implies $(*)$ and $(**)$*: take $e'_i = e^*_i(\theta)$ for $(*)$; take $a = f(\theta)$ and $e'_i \in E^\ell_i(\theta')$ to get $c_i(e^*_i(\theta), \theta') \le 0$, so $e^*(\theta) \in E^\ell(\theta')$; and for $e'_i \in E^\ell_i(\theta') \setminus E^\ell_i(\theta)$ the antecedent holds for every $a$, as $e'_i$ is prohibitively costly at $\theta$, so the consequent shows that $f(\theta)$ maximizes $u_i(\cdot, \theta')$. *$(*)$ and $(**)$ imply the hypothesis*: if $e'_i \notin E^\ell_i(\theta')$ the consequent holds because $e'_i$ is prohibitively costly at $\theta'$ and $e^*_i(\theta)$ is costless there; if $e'_i \in E^\ell_i(\theta)$ the implication follows from $(*)$; and for $e'_i \in E^\ell_i(\theta') \setminus E^\ell_i(\theta)$, $f(\theta)$ maximizes $u_i(\cdot, \theta')$, so the consequent holds.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](../implementation-with-evidence/evidence-monotonicity.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.1, Proposition 2 (p. 342), and its proof in the Appendix (pp. 351–352).
