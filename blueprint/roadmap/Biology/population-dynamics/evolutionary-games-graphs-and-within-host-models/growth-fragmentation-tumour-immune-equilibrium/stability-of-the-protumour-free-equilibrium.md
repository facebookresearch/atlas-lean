# Stability of the protumour-free equilibrium

This page asks when the equilibrium with a residual tumour and no protumour immune cells exists in the space-homogeneous ODE reduction of a size-structured tumour-immune model, and whether that equilibrium is stable.

**Model.** In the space-homogeneous reduction of the size-structured tumour-immune model with constant growth rate $V$, constant division rate $a>0$, activation $g(\mu_1)=\mu_1$, and constant source $S$, the tumour cell number $\mu_0$, tumour mass $\mu_1$, effector cells $c$, protumour cells $c_r$ and cytokines $I$ satisfy

$$
\begin{aligned}
\mu_0'&=\mu_0(a-\delta c), & \mu_1'&=V(1+b_1c_r)\mu_0-\delta\mu_1c,\\
c'&=\mu_1S-\gamma c-k_rcI-k_cc\,c_r, & c_r'&=k_rcI-\gamma_rc_r,\qquad I'=\psi(\mu_1)-\tau I,
\end{aligned}
$$

where $\psi(\mu_1)=\bar\psi(\mu_1-m)_+$ switches on cytokine production above a critical mass $m>0$, and all rates are positive.

Here $V$ is the growth rate of the tumour cells and $a$ is their division rate. $\delta$ is the strength of the killing of tumour cells by effector cells, and $b_1$ is the enhancement of tumour growth by protumour cells. $S$ is the source of naive immune cells from which effector cells are activated. $\gamma$ and $\gamma_r$ are the death rates of effector and protumour cells. $k_r$ is the rate at which cytokines convert effector cells into protumour cells, and $k_c$ is the rate at which protumour cells suppress effector cells. $\bar\psi>0$ is the cytokine production constant, $\tau$ is the damping rate of cytokines, and $(x)_+=\max(x,0)$.

The protumour-free state is admissible when it is an equilibrium of the system. The Jacobian $J^{NP}$ at that state is the matrix of partial derivatives of the right-hand side with respect to $(\mu_0,\mu_1,c,c_r,I)$, evaluated at the state. It exists when $\mu_1^{NP}\neq m$, because $\psi$ is differentiable at every $\mu_1\neq m$ but not at $\mu_1=m$. Its characteristic polynomial is $p(\lambda)=\det(J^{NP}-\lambda\,\mathrm{Id})$. The state is linearly stable when all eigenvalues of $J^{NP}$ have negative real part.

**Theorem.** The protumour-free equilibrium
$$
(\mu_0,\mu_1,c,c_r,I)^{NP}=\Bigl(\frac{\gamma a^2}{\delta VS},\ \frac{\gamma a}{\delta S},\ \frac{a}{\delta},\ 0,\ 0\Bigr)
$$
is admissible exactly when $\mu_1^{NP}\le m$, that is $a/\delta\le mS/\gamma$. When $\mu_1^{NP}<m$, the Jacobian $J^{NP}$ exists and its characteristic polynomial is
$$
p(\lambda)=-(\gamma_r+\lambda)(\tau+\lambda)\bigl(\lambda^3+(\gamma+a)\lambda^2+2a\gamma\lambda+\gamma a^2\bigr),
$$
and whenever admissible with $\mu_1^{NP}<m$ it is linearly stable for all positive parameters.

## Depends on

- [Existence of small-tumour equilibrium phases in a size- and space-structured immune model](existence-of-small-tumour-equilibrium-phases-in-a-size-and-space-structured-immune-model.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Expansion

At $NP$ cytokines vanish below threshold, so $c_r$ and $I$ decouple with eigenvalues $-\gamma_r$ and $-\tau$. The remaining cubic has positive coefficients and satisfies the Routh-Hurwitz inequality $(\gamma+a)\cdot 2a\gamma-\gamma a^2=\gamma a(2\gamma+a)>0$, so all roots lie in the left half-plane; the ratio $\gamma/a$ decides whether the approach is monotone or oscillatory. The effector level at equilibrium, $a/\delta$, is the per-capita kill that exactly offsets division, the ODE shadow of the eigenvalue balance in the structured model. Once $a/\delta$ exceeds $mS/\gamma$ the protumour-free state ceases to exist, cytokines switch on, and protumour cells can drive tumour escape.

## Sources

- Atsou K, Anjuère F, Braud VM, Goudon T. A size and space structured model of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in tumorigenesis. *PLoS ONE* (2021) e0259291. <https://doi.org/10.1371/journal.pone.0259291>. PMCID: PMC8608488. Section *A simplified model to assess the role of the parameters on damping and escape*, equilibrium (NP), condition (16), the Jacobian $J^{NP}$ and its characteristic polynomial.
