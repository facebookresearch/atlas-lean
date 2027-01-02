# Reduction of the MFALK to the ribosome flow model

Fix $n \ge 1$ and nonnegative forward rates $\lambda_0,\ldots,\lambda_n$. Suppose all backward, attachment and detachment rates vanish. Then at every state $x \in \mathbb R^n$ the [MFALK vector field](mfalk-model.md) is the ribosome flow field:

$$F_i(x) = \lambda_{i-1}x_{i-1}(1-x_i) - \lambda_i x_i(1-x_{i+1}),\qquad 1 \le i \le n.$$

The reservoir values are $x_0=1$ and $x_{n+1}=0$. Both conventions apply to the single equation when $n=1$.

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
