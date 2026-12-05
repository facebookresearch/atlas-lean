# Conjecture: unique optimal alignment deviation level

In the i.i.d. alignment model with penalties $(\mu,\delta)\in[0,\infty]^2$, write $r(q)$ for the upper-tail rate of the global score at level $q$. In the negative phase, where equation (8) defines $b$, Arratia and Waterman's Conjecture 3 says that exactly one level $q_*=f(\mu,\delta)>0$ achieves $q_*/r(q_*)=b$. For every other $q>0$, the conjecture requires $q/r(q)<b$. The paper presents this as a conjecture about the optimum, not an assertion that the score's rate function is differentiable or strictly convex.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Growth constant](growth-const.md)
- [Rate function](rate.md)
- [Logarithmic coefficient](log-coeff.md)
- [Local alignment with infinite penalties](infinite-penalties-for-local-alignment.md)

## Expansion

Make the admissible positive score levels and rate conventions explicit. Separate existence of an optimal level from strict inequality away from it, and preserve the meaning of $b$ in the negative phase. Do not infer uniqueness merely from the definition of a maximum.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Section 2, equation (8) and Conjecture 3 (p. 206).
