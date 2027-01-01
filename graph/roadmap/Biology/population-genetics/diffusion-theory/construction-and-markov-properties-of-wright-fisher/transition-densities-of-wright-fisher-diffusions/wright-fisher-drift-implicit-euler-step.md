# Unique solvability of the Wright–Fisher drift-implicit Euler step

**Lemma (Neuenkirch and Szpruch, Lemma 2.3 applied in Section 3.5).** Let $a,b,\gamma>0$ satisfy $2a/\gamma^2\ge 1$ and $2(b-a)/\gamma^2\ge 1$. Define the Lamperti drift on $(0,\pi)$ by

$$f(u)=(a-\gamma^2/4)\cot(u/2)-(b-a-\gamma^2/4)\tan(u/2).$$

For every step size $h>0$ and every $c\in\mathbb R$, the equation $u-hf(u)=c$ has exactly one solution $u\in(0,\pi)$. In the backward Euler–Maruyama update, $c$ is the current iterate plus $\gamma$ times the Brownian increment over the step.

Under equation (35), the Wright–Fisher solution started in $(0,1)$ stays there, so its Lamperti transform takes values in $(0,\pi)$, as required by Assumption 2.1. The derivative displayed in Section 3.5 is negative on $(0,\pi)$: both $a-\gamma^2/4$ and $b-a-\gamma^2/4$ are positive. Thus $(u-v)(f(u)-f(v))\le 0$ for all $u,v\in(0,\pi)$. Lemma 2.3 applies with one-sided Lipschitz constant $K=0$, so the condition $Kh<1$ imposes no restriction on $h$.

## Proof depends on

- [Unique strong solution of the Wright–Fisher stochastic differential equation](../../wright-fisher-diffusion-with-mutation/unique-strong-solution-of-the-wf-sde.md)

## Sources

- A. Neuenkirch and L. Szpruch, *First order strong approximations of scalar SDEs defined in a domain*, Numer. Math. 128 (2014), 103–136, Section 2.2, equation (7), Assumptions 2.1–2.2 and Lemma 2.3; Section 3.5, equation (35) and the derivative calculation (arXiv v1, p. 18). <https://doi.org/10.1007/s00211-014-0606-4> <https://arxiv.org/abs/1209.0390v1>
