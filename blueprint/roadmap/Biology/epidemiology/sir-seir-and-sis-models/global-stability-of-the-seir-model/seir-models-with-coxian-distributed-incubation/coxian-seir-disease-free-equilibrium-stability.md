# Coxian SEIR: disease-free equilibrium stability

This page concerns the SEIR epidemic model whose incubation period has a Coxian (phase-type) distribution. It asks when the disease-free equilibrium of this model is globally asymptotically stable, in terms of the basic reproduction number.

**Model.** The incubation period is Coxian. An exposed individual enters stage $E_n$ and leaves stage $E_i$ at rate $\lambda_i>0$. On leaving, it becomes infectious with probability $p_{i-1}$, or it moves to stage $E_{i-1}$ with probability $\bar p_{i-1}=1-p_{i-1}$, where $0<p_i<1$ for $i=1,\dots,n-1$. From the last stage $E_1$ it becomes infectious with probability $p_0=1$. Here $n$ is the number of stages, and $S$, $E_i$, $I$, $R$ are the fractions of the population that are susceptible, exposed in stage $i$, infectious and recovered. The population is normalized, $\mu$ is the birth and death rate, $\bar\beta$ is the constant contact rate and $\gamma$ is the recovery rate. The model is

$$
\begin{aligned}
S'&=\mu-\bar\beta SI-\mu S, & E_n'&=\bar\beta SI-(\lambda_n+\mu)E_n,\\
E_i'&=\bar p_i\lambda_{i+1}E_{i+1}-(\lambda_i+\mu)E_i\ \ (i=n-1,\dots,1), & I'&=\sum_{i=0}^{n-1}p_i\lambda_{i+1}E_{i+1}-(\gamma+\mu)I,
\end{aligned}
$$

with $R'=\gamma I-\mu R$. The disease-free equilibrium is the point $\mathcal E^d=(S,E_n,\dots,E_1,I,R)=(1,0,\dots,0)$. The domain $\Omega_d$ is the set of nonnegative states with no exposed, infectious or recovered individuals:

$$
\Omega_d=\{(S,E_n,E_{n-1},\dots,E_1,I,R)\in\mathbb R_{\ge0}^{n+3}:E_n=E_{n-1}=\dots=E_1=I=R=0\}.
$$

**Basic reproduction number.**

$$
R_0=\frac{\bar\beta}{\gamma+\mu}\sum_{i=0}^{n-1}a_i\prod_{k=1}^{n-i}\frac{\lambda_{n+1-k}}{\lambda_{n+1-k}+\mu},\qquad a_i=p_i\prod_{j=1}^{n-1-i}\bar p_{j+i}.
$$

**Theorem.** If $R_0\le1$ the disease-free equilibrium is globally asymptotically stable in the domain $\Omega_d$.

## Expansion

Global stability uses a Lyapunov function with weights proportional to the probability of eventually becoming infectious from each stage, generalizing the SEIR proof; the structure of the stage chain makes the cross terms cancel.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- Sungchan Kim, Jong Hyuk Byun, Il Hyo Jung, "Global Stability of an SEIR Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian Distribution", arXiv:1906.05556: Section 4, Theorem 1. <https://doi.org/10.48550/arXiv.1906.05556>
