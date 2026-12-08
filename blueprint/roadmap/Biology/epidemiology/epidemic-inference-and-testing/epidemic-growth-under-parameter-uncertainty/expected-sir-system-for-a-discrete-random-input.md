# Expected SIR system for a discrete random input

This page asks which equations the expected trajectory of an SIR model with random contact and recovery rates satisfies when the random input takes finitely many values, and how they relate to compartmental models with detected and undetected infected.

**Setting.** Consider the SIR model with a random input $z$,

$$S'(z,t) = -\beta(z) S I, \qquad I'(z,t) = \beta(z) S I - \gamma(z) I, \qquad R'(z,t) = \gamma(z) I,$$

where $S$, $I$ and $R$ are the fractions of susceptible, infectious and recovered individuals, $\beta(z)$ is the contact rate and $\gamma(z)$ the recovery rate. The input $z$ takes the values $z_1, \dots, z_n$ with probabilities $p_k = P(z = z_k)$, $\sum_{k=1}^n p_k = 1$. For a quantity $F$ we write $F_k = F(z_k)$, so $S_k, I_k, \beta_k = \beta(z_k), \gamma_k = \gamma(z_k)$, and $\bar F(t) = \mathbb{E}[F(\cdot, t)] = \sum_{k=1}^n p_k F_k$ for its expected value; in particular $\bar S = \sum_k p_k S_k$ and $\bar R = \sum_k p_k R_k$.

**Proposition.** For a discrete random input taking values $z_k$ with probabilities $p_k$, the expected SIR trajectory $\bar S, \bar I = \sum_k p_k I_k, \bar R$ satisfies a multi-compartment system with infected subclasses $p_k I_k$, transmission rates $\tilde\beta_k = S_k\beta_k/\bar S$ and recovery rates $\gamma_k$, namely $\bar S' = -\bar S \sum_{k=1}^n \tilde\beta_k p_k I_k$, $\bar I' = \bar S \sum_{k=1}^n \tilde\beta_k p_k I_k - \sum_{k=1}^n \gamma_k p_k I_k$, $\bar R' = \sum_{k=1}^n \gamma_k p_k I_k$; with two values it has the form of a detected/undetected infection model, with detected infected $I_d = p_1 I_1$ and undetected infected $I_u = p_2 I_2$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

None.

## Expansion

The system follows by writing each realization's SIR equations, multiplying by $p_k$ and summing, and absorbing the realization-dependent susceptible fractions into the rates $\tilde\beta_k$.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, Remark 1, Eqs. (21)–(23). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
