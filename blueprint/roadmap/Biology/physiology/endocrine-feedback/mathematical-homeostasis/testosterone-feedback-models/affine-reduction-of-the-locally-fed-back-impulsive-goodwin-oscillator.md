# Affine reduction of the locally fed-back impulsive Goodwin oscillator

When the gain of the local feedback is small, an affine change of the tropic and effector coordinates removes the local feedback and the basal level from the impulsive Goodwin oscillator with local affine feedback, turning it into an ordinary impulsive Goodwin oscillator with modified decay rates and shifted modulation functions.

**Setting.** Consider the [impulsive Goodwin oscillator with local affine feedback](impulsive-goodwin-oscillator-with-local-affine-feedback.md), and assume the small-gain condition

$$0\le k<k_*:=\frac{(b_2-b_3)^2}{4g_2}.$$

Let

$$\rho=\frac{(b_2-b_3)-\sqrt{(b_2-b_3)^2-4kg_2}}{2g_2},\qquad \alpha=-\frac{\mu(b_3+\rho g_2)}{b_2b_3+kg_2},\qquad \beta=-\frac{\mu g_2}{b_2b_3+kg_2},$$

and define the affine change of state

$$z_1=R,\qquad z_2=L+\rho T+\alpha,\qquad z_3=T+\beta .$$

**Statement.** The map $(R,L,T)\mapsto(z_1,z_2,z_3)$ is a one-to-one correspondence between the solutions of the model and the solutions of the impulsive Goodwin oscillator

$$\dot z=\tilde Az\quad(t\ne t_n),\qquad z(t_n^+)=z(t_n)+B\lambda_n,\qquad \lambda_n=\tilde\Psi(z_3(t_n)),\qquad t_{n+1}=t_n+\tilde\Phi(z_3(t_n)),\qquad t_0=0,$$

with

$$\tilde A=\begin{pmatrix}-b_1&0&0\\ g_1&-\tilde b_2&0\\ 0&g_2&-\tilde b_3\end{pmatrix},\qquad \tilde b_2=b_2-\rho g_2>0,\qquad \tilde b_3=b_3+\rho g_2>0,\qquad \tilde\Phi(y)=\Phi(y-\beta),\quad \tilde\Psi(y)=\Psi(y-\beta).$$

$\tilde\Phi$ and $\tilde\Psi$ are monotone in the same senses as $\Phi$ and $\Psi$ and satisfy the same bounds.

## Context

The source uses this reduction to invoke a unique-1-cycle theorem that assumes $C^1$ modulation functions. That regularity is not assumed here, and this page asserts no cycle-existence or uniqueness result. The change of state is affine but does not preserve positivity, so positive trajectories of the reduced system can correspond to trajectories of the model that leave the positive orthant. The source states that under (20), $\rho\le0$ if and only if $b_3\ge b_2$. As printed this is false at an endpoint, and this page does not adopt it. Under the strict condition (20), $b_2\ne b_3$, since $b_2=b_3$ gives $k_*=0$ and no admissible $k$. With $\delta$ as in the Expansion, the derived classification is: $\rho<0$ if and only if $b_3>b_2$; $\rho=0$ if and only if $k=0$ and $b_2>b_3$; and $\rho>0$ if and only if $k>0$ and $b_2>b_3$. The reduced system has the form of the [continuously forced impulsive Goodwin oscillator](impulsive-goodwin-oscillator-with-exogenous-input.md) with zero input. It matches that page's definition only when $\tilde\Phi$ and $\tilde\Psi$ also meet its stronger assumptions: continuity, and monotonicity in its stated sense. The bounds and strict positivity hold here already.

## Depends on

- [Impulsive Goodwin oscillator with local affine feedback](impulsive-goodwin-oscillator-with-local-affine-feedback.md)

## Proof depends on

- [Impulsive Goodwin oscillator with local affine feedback](impulsive-goodwin-oscillator-with-local-affine-feedback.md)

## Expansion

This page follows the source's condition (20) as printed, with strict inequality $k<k_*$; at $k=k_*$, the excluded double-root case, the same algebra would still apply, but the page does not state it. The small-gain condition makes $\rho$ real, and $\rho$ is a root of $g_2\rho^2-(b_2-b_3)\rho+k=0$, that is $\rho b_2-\rho b_3-\rho^2g_2-k=0$. Writing $\delta=\sqrt{(b_2-b_3)^2-4kg_2}\le|b_2-b_3|<b_2+b_3$, one has $\tilde b_2=(b_2+b_3+\delta)/2>0$ and $\tilde b_3=(b_2+b_3-\delta)/2>0$.

Differentiating $z_2=L+\rho T+\alpha$ and substituting $L=z_2-\rho(z_3-\beta)-\alpha$ and $T=z_3-\beta$ gives

$$\dot z_2=g_1z_1-(b_2-\rho g_2)z_2+(\rho b_2-\rho b_3-\rho^2g_2-k)z_3+\bigl[\mu+k\beta+b_2(\alpha-\rho\beta)+\rho\bigl(g_2(\rho\beta-\alpha)+b_3\beta\bigr)\bigr],$$

$$\dot z_3=g_2z_2-(\rho g_2+b_3)z_3+\bigl(g_2(\rho\beta-\alpha)+b_3\beta\bigr).$$

The $z_3$ coefficient in $\dot z_2$ vanishes by the choice of $\rho$. The constant in $\dot z_3$ vanishes when $\alpha=\rho\beta+b_3\beta/g_2$, and then the constant in $\dot z_2$ becomes $\mu+(k+b_2b_3/g_2)\beta$, which vanishes for the stated $\beta$; this gives the stated $\alpha$. The $R$ equation and the jumps act only on $z_1=R$, and $T(t_n)=z_3(t_n)-\beta$, which gives $\tilde\Phi,\tilde\Psi$. The map and its inverse are affine and act pointwise in time, so they carry solutions to solutions in both directions.

## Sources

- H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao, "Impulsive model of endocrine regulation with a local continuous feedback", *Mathematical Biosciences* 310 (2019) 128–135, <https://doi.org/10.1016/j.mbs.2019.02.006>; read as the authors' accepted manuscript of the published article, deposited in the Politecnico di Torino repository at <https://iris.polito.it/bitstream/11583/2727589/1/MathBiosceinces.pdf> (numbering below is the manuscript's; the published version was not read): Section 3, condition (20) and the definition (21) of $\rho$; Section 3.1, the transformation (23), the transformed equations, (24)–(26) and Lemma 1, with the discussion of positivity after it. The displays were read in the page images; the computations above were checked.
