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

$\tilde\Phi$ and $\tilde\Psi$ satisfy the same bounds as $\Phi$ and $\Psi$, so the transformed system is a special case of the impulsive Goodwin oscillator.

## Context

The source uses this reduction to carry over to the model a unique-1-cycle theorem for the impulsive Goodwin oscillator, a theorem that assumes continuously differentiable modulation functions; this page states the reduction only. The source notes that, unlike solutions of the impulsive Goodwin oscillator, solutions of the model that start in the positive octant may leave it. The source's remark on the sign of $\rho$ under the small-gain condition is not stated here.

## Depends on

- [Impulsive Goodwin oscillator with local affine feedback](impulsive-goodwin-oscillator-with-local-affine-feedback.md)
- [Params](params.md)
- [Modulation](modulation.md)
- [Is Solution](is-solution.md)

## Proof depends on

- [Impulsive Goodwin oscillator with local affine feedback](impulsive-goodwin-oscillator-with-local-affine-feedback.md)
- [Params](params.md)
- [Modulation](modulation.md)
- [Is Solution](is-solution.md)

## Expansion

The proof follows the source. Differentiating $z_2=L+\rho T+\alpha$ and substituting $L=z_2-\rho(z_3-\beta)-\alpha$ and $T=z_3-\beta$ gives

$$\dot z_2=g_1z_1-(b_2-\rho g_2)z_2+(\rho b_2-\rho b_3-\rho^2g_2-k)z_3+\mu+k\beta+b_2(\alpha-\rho\beta)+\rho\bigl(g_2(\rho\beta-\alpha)+b_3\beta\bigr),$$

$$\dot z_3=g_2z_2-(\rho g_2+b_3)z_3+\bigl(g_2(\rho\beta-\alpha)+b_3\beta\bigr).$$

The coefficient $\rho b_2-\rho b_3-\rho^2g_2-k$ vanishes by the choice of $\rho$, and the stated $\alpha$ and $\beta$ are the solution of $g_2(\rho\beta-\alpha)+b_3\beta=0$ and $\mu+k\beta+b_2(\alpha-\rho\beta)=0$, which removes both constants. The equation for $R$ and the jumps act only on $z_1=R$, and $T(t_n)=z_3(t_n)-\beta$, which gives $\tilde\Phi$ and $\tilde\Psi$. The map and its inverse are affine and act pointwise in time, so they carry solutions to solutions in both directions.

## Sources

- H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao, "Impulsive model of endocrine regulation with a local continuous feedback", *Mathematical Biosciences* 310 (2019) 128–135, <https://doi.org/10.1016/j.mbs.2019.02.006>; cited in the authors' accepted manuscript (Elsevier postprint) in the Politecnico di Torino repository, <https://iris.polito.it/bitstream/11583/2727589/1/MathBiosceinces.pdf>, whose numbering is used here: Section 3, condition (20) and the definition (21) of $\rho$; Section 3.1, the transformation (23), the transformed equations, (24)–(26), Lemma 1 and the discussion of positivity after it.
