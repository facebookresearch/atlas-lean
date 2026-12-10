
# Firm social-value equation

In the [planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md), let the aggregate states be $Z = \{z_1, \dots, z_n\}$. Fix social values of a worker $M = (\mu_1, \dots, \mu_n) \in [0, \infty)^n$, one for each aggregate state, and an employment bound $\bar L > 0$ large enough that the bound $(1 - s)L + mV \le \bar L$ does not bind (as in the proof of Lemma A.4(a)), and write $S = [0, \bar L] \times X \times \{1, \dots, n\}$. For a bounded function $G \colon S \to \mathbb R$ define $T_M G \colon S \to \mathbb R$ by

$$(T_M G)(L, x, i) = \sup \Bigl\{ x z_i F(L) - b L - f - \mu_i \bigl[ L + \lambda(m) V \bigr] - C(V, L, x z_i) + \beta (1 - \delta) \sum_{x^+ \in X} \sum_{j = 1}^{n} \pi(x^+ \mid x)\, \psi(z_j \mid z_i)\, G\bigl( (1 - s) L + m V,\ x^+,\ j \bigr) \Bigr\},$$

where the supremum is over $\delta \in [\delta_0, 1]$, $s \in [s_0, 1]$, $V \ge 0$ and $m \in [0, 1)$ with $(1 - s) L + m V \le \bar L$. The *firm social-value equation* is $G = T_M G$, and its solutions are the bounded functions $G \colon S \to \mathbb R$ with $G = T_M G$. The value $G(L, x, i)$ is read as the social value of a firm with $L$ workers and idiosyncratic productivity $x$ in aggregate state $z_i$: flow output, net of the opportunity cost $b$ of employment, of operating and recruitment costs and of the social cost $\mu_i$ of the workers tied to the firm, plus the discounted continuation value if the firm survives.

The *entry condition* for $(G, M)$ is $\sum_{x \in X} \pi_0(x)\, G(0, x, i) = K(z_i)$ for $i = 1, \dots, n$: the expected social value of an entrant equals the setup cost in every aggregate state.

## Depends on

- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): Section 2.3.1, equations (14) and (15). The source writes (14) with a maximum and without the bound $\bar L$ on next-period employment, and takes $\bar L$ large enough that the bound does not bind (proof of Lemma A.4(a) in Appendix A); this page writes the supremum and imposes the bound explicitly.
