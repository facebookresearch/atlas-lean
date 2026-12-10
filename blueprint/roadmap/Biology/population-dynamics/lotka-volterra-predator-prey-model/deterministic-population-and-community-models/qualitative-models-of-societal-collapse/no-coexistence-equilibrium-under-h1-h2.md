# No coexistence equilibrium under H1–H2

This page asks whether the generic HANDY-type system for total food, Commoners and Elites can have a steady state at which both human populations are present. It assumes only smoothness of the change rates and the mild-shortage hypothesis.

**Setting.** The HANDY model of Motesharrei, Rivas and Kalnay couples a human population, split into Commoners $C$ (who produce wealth) and Elites $E$ (who consume it at a higher rate), to natural resources and accumulated wealth. The analysis replaces its explicit equations by a generic system for total food resources $B$,

$$B'=B\,R_B(B,C,E),\qquad C'=C\,R_C(B,C,E),\qquad E'=E\,R_E(B,C,E),$$

with $B,C,E>0$. Here $'$ denotes the time derivative, and $R_B,R_C,R_E$ are the per capita change rates. They are real functions on $\Omega=\{(B,C,E):B,C,E\ge0\}$ with no explicit formula. The system is subject to qualitative hypotheses:

- **H$_1$** $R_B,R_C,R_E$ are $C^1$ and $(B,C,E)$ is a solution;
- **H$_2$** (mild shortage) $R_E>0$ whenever $R_C=0$.

An *equilibrium* of the system is a state $(B,C,E)$ at which $B'=C'=E'=0$.

**Proposition.** Under H$_1$–H$_2$ there is no equilibrium with $C>0$ and $E>0$.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Proposition 1, <https://doi.org/10.48550/arXiv.1908.02870>.
