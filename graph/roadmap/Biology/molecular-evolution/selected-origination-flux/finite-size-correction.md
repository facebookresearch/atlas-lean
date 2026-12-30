# Finite-size correction to the weak-selection rate

Let $N$ be a positive integer, $u\in[0,1]$ the mutation probability per
copy per generation and $s\in\mathbb R$ the genic selection coefficient.
Take the effective and census sizes both equal to $N$. In the single-mutant
diffusion model use [Kimura's fixation function](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
$U_\sigma(x)$ at scaled coefficient $\sigma=2Ns$ and starting frequency
$x=1/(2N)$. Write

$$\pi_N(s)=U_{2Ns}\!\left(\frac{1}{2N}\right),\qquad
J_N(s)=2Nu\pi_N(s).$$

This is the [expected flux of successful origins](successful-origins.md)
when the conditional fixation probabilities for those births are $\pi_N(s)$.
Otherwise it specifies a single-mutant approximation.

Compare $J_N(s)$ with the [weak-selection model](weak-selection-rate.md)
$k(u,4Ns)=uF(4Ns)$. At neutrality $J_N(0)=k(u,0)=u$. For $s\ne 0$,

$$J_N(s)=2Nu\,\frac{1-e^{-2s}}{1-e^{-4Ns}}
=k(u,4Ns)\,\frac{1-e^{-2s}}{2s}.$$

For $u>0$ the ratio $J_N(s)/k(u,4Ns)$ is less than one for $s>0$ and
greater than one for $s<0$. For $u=0$ both rates vanish.

For each fixed real $S$, as $N\to\infty$ through positive integers,

$$2N\pi_N\!\left(\frac{S}{4N}\right)\longrightarrow F(S),\qquad
J_N\!\left(\frac{S}{4N}\right)\longrightarrow uF(S).$$

## Depends on

- [Expected number of successful mutation origins](successful-origins.md)
- [Kimura's fixation probability](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [Weak-selection substitution rate](weak-selection-rate.md)

## Proof depends on

- [Kimura's fixation probability lies in the unit interval](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-mem-icc.md)
- [Nonvanishing denominator away from neutrality](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/one-sub-exp-ne-zero.md)
- [Kimura's fixation probability in terms of $4Ns$](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-two-mul-mul.md)
- [Neutral fixation probability](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [Positivity of the slope constant](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope-pos.md)
- [Scaled new-mutant limit at fixed selection parameter](../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/tendsto-nat-cast-mul-one-div-of-kimura-f.md)

## Sources

- ATLAS, `Domains.Biology.PopulationGenetics.Diffusion.WrightFisher`, `kimuraFixation` and `kimuraSlope`, for $U$ and $F(S)=K_{S/2}$. The finite-size rate comparison and its fixed-$S$ limit in these units are derived here.
