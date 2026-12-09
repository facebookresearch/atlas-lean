# Difference equations for wages and export prices in global supply chains

In the model of the page [free trade equilibrium with sequential production](free-trade-equilibrium-with-sequential-production.md), take a free trade equilibrium with stages $0 = S_0 < S_1 < \dots < S_C = S$ given by [vertical specialization](vertical-specialization.md), and write $N_c = S_c - S_{c-1}$ for the measure of stages that country $c$ performs and $p_c = p(S_c)$ for the price of country $c$'s exports.

**Theorem.** The wages and export prices satisfy

$$w_{c+1} = w_c + (\lambda_c - \lambda_{c+1}) p_c \quad (c < C), \qquad p_c = e^{\lambda_c N_c} p_{c-1} + \bigl(e^{\lambda_c N_c} - 1\bigr) \frac{w_c}{\lambda_c} \quad (c \in \mathcal C),$$

with boundary conditions $p_0 = 0$ and $p_C = 1$.

The first equation says that at the cutoff stage $S_c$ countries $c$ and $c + 1$ have the same unit cost; so wages strictly increase along the chain, and $w_{c+1}/w_c = 1 + (\lambda_c - \lambda_{c+1})/(w_c/p_c)$.

## Depends on

- [Free trade equilibrium with sequential production](free-trade-equilibrium-with-sequential-production.md)
- [Vertical specialization in global supply chains](vertical-specialization.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- A. Costinot, J. Vogel and S. Wang, "An elementary theory of global supply chains", *Review of Economic Studies* 80(1):109–144, 2013, <https://doi.org/10.1093/restud/rds023>: Section 3.2, Lemma 2 and equations (7)–(8), derived from the zero-profit condition (2); the relative-wage form is equation (9) of Section 4.2. (Read in the published version.)
