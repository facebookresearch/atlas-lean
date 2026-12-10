# Coxian SEIR: unique endemic equilibrium iff R0 > 1

This page concerns the equilibria of the SEIR epidemic model with Coxian-distributed incubation. It asks, in terms of the basic reproduction number, when the model has an equilibrium at which the disease persists, and how many such equilibria there are.

**Model.** The incubation period is Coxian. An exposed individual enters stage $E_n$ and leaves stage $E_i$ at rate $\lambda_i>0$. On leaving, it becomes infectious with probability $p_{i-1}$, or it moves to stage $E_{i-1}$ with probability $\bar p_{i-1}=1-p_{i-1}$, where $0<p_i<1$ for $i=1,\dots,n-1$. From the last stage $E_1$ it becomes infectious with probability $p_0=1$. Here $n$ is the number of stages, and $S$, $E_i$, $I$, $R$ are the fractions of the population that are susceptible, exposed in stage $i$, infectious and recovered. The population is normalized, $\mu$ is the birth and death rate, $\bar\beta$ is the constant contact rate and $\gamma$ is the recovery rate. The model is

$$
\begin{aligned}
S'&=\mu-\bar\beta SI-\mu S, & E_n'&=\bar\beta SI-(\lambda_n+\mu)E_n,\\
E_i'&=\bar p_i\lambda_{i+1}E_{i+1}-(\lambda_i+\mu)E_i\ \ (i=n-1,\dots,1), & I'&=\sum_{i=0}^{n-1}p_i\lambda_{i+1}E_{i+1}-(\gamma+\mu)I,
\end{aligned}
$$

with $R'=\gamma I-\mu R$. An endemic equilibrium is an equilibrium $(S^*,E_n^*,\dots,E_1^*,I^*,R^*)$ of this system whose components are all positive.

**Basic reproduction number.**

$$
R_0=\frac{\bar\beta}{\gamma+\mu}\sum_{i=0}^{n-1}a_i\prod_{k=1}^{n-i}\frac{\lambda_{n+1-k}}{\lambda_{n+1-k}+\mu},\qquad a_i=p_i\prod_{j=1}^{n-1-i}\bar p_{j+i}.
$$

**Theorem.** If $R_0>1$ there is a unique endemic equilibrium; no endemic equilibrium exists when $R_0\le1$.

## Expansion

The product formula is the probability of reaching $I$ alive, summed over the exit stage.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Sungchan Kim, Jong Hyuk Byun, Il Hyo Jung, "Global Stability of an SEIR Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian Distribution", arXiv:1906.05556: Section 4, Theorem 2 (the second theorem of Section 4). <https://doi.org/10.48550/arXiv.1906.05556>
