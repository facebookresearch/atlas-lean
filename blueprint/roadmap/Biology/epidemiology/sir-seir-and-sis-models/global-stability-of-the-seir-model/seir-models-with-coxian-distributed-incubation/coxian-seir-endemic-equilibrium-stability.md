# Coxian SEIR: endemic equilibrium stability

This page concerns the SEIR epidemic model with Coxian-distributed incubation above the epidemic threshold. It asks whether the endemic equilibrium attracts every solution that starts with all compartments positive.

**Model.** The incubation period is Coxian. An exposed individual enters stage $E_n$ and leaves stage $E_i$ at rate $\lambda_i>0$. On leaving, it becomes infectious with probability $p_{i-1}$, or it moves to stage $E_{i-1}$ with probability $\bar p_{i-1}=1-p_{i-1}$, where $0<p_i<1$ for $i=1,\dots,n-1$. From the last stage $E_1$ it becomes infectious with probability $p_0=1$. Here $n$ is the number of stages, and $S$, $E_i$, $I$, $R$ are the fractions of the population that are susceptible, exposed in stage $i$, infectious and recovered. The population is normalized, $\mu$ is the birth and death rate, $\bar\beta$ is the constant contact rate and $\gamma$ is the recovery rate. The model is

$$
\begin{aligned}
S'&=\mu-\bar\beta SI-\mu S, & E_n'&=\bar\beta SI-(\lambda_n+\mu)E_n,\\
E_i'&=\bar p_i\lambda_{i+1}E_{i+1}-(\lambda_i+\mu)E_i\ \ (i=n-1,\dots,1), & I'&=\sum_{i=0}^{n-1}p_i\lambda_{i+1}E_{i+1}-(\gamma+\mu)I,
\end{aligned}
$$

with $R'=\gamma I-\mu R$. It is posed on the invariant simplex $\Omega=\{(S,E_n,\dots,E_1,I,R)\in\mathbb R_{\ge0}^{n+3}:S+\sum_{j=1}^nE_j+I+R=1\}$. The interior of $\Omega$ is the set of points of $\Omega$ whose components are all positive. An endemic equilibrium is an equilibrium of this system whose components are all positive.

**Basic reproduction number.**

$$
R_0=\frac{\bar\beta}{\gamma+\mu}\sum_{i=0}^{n-1}a_i\prod_{k=1}^{n-i}\frac{\lambda_{n+1-k}}{\lambda_{n+1-k}+\mu},\qquad a_i=p_i\prod_{j=1}^{n-1-i}\bar p_{j+i}.
$$

**Theorem.** If $R_0>1$, let $\mathcal E^*$ be the unique endemic equilibrium; it is globally asymptotically stable in the interior of $\Omega$.

## Expansion

Global stability uses Volterra-type Lyapunov functions $\sum_ic_i(x_i-x_i^*\ln x_i)$ with weights proportional to the probability of eventually becoming infectious from each stage, generalizing the SEIR proof; the graph-theoretic structure of the stage chain makes the cross terms cancel.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Coxian SEIR: unique endemic equilibrium iff R0 > 1](coxian-seir-unique-endemic-equilibrium-iff-r0-1.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- Sungchan Kim, Jong Hyuk Byun, Il Hyo Jung, "Global Stability of an SEIR Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian Distribution", arXiv:1906.05556: Section 4, Theorem 3. <https://doi.org/10.48550/arXiv.1906.05556>
