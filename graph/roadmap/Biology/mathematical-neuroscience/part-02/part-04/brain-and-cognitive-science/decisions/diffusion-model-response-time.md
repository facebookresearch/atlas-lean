# Response time and nondecision time in the diffusion model

**Definition.** Let $(C, T)$ be the two-boundary Wiener diffusion decision
process with parameters $(v, a, z, s)$, driven by the Brownian motion $W$. Let
$U$ be a random variable with $U \ge 0$ almost surely and $U$ independent of
$W$; $U$ is the *nondecision time*. The *response time* is

$$
\mathrm{RT} = T + U,
$$

and the *observation* of one trial of the diffusion model is the pair
$(C, \mathrm{RT})$.

The time $T$ models the decision stage. The time $U$ collects all stages outside
it, such as stimulus encoding and response execution, and is added to $T$.

**Special cases.**

- Constant nondecision time: $U \equiv T_{er}$ for a number $T_{er} \ge 0$.
  Then $\mathrm{RT} = T + T_{er}$ is a shift of the decision time.
- Uniform nondecision time: $U$ is uniform on
  $[T_{er} - s_t/2,\ T_{er} + s_t/2]$ with $0 \le s_t \le 2 T_{er}$; its mean is
  $T_{er}$, and $s_t = 0$ gives the constant case.

**Edge cases.**

- The choice $C$ is a function of the path of $X$ alone; $U$ changes the timing
  of a response but never which response is made.
- If $z \in \{0, a\}$ then $T = 0$ and $\mathrm{RT} = U$.
- With constant $U \equiv T_{er}$, every response time satisfies
  $\mathrm{RT} \ge T_{er}$, so the lower endpoint of the response-time support is $T_{er}$; for an interior start the decision time is positive almost surely.

## Worked example

Take the uniform case with $s_t = 100$ ms. The variance of $U$ is
$s_t^2 / 12$, so its standard deviation is $s_t / (2\sqrt{3}) \approx 28.9$ ms.
Since $U$ and $T$ are independent, variances add whenever both are finite:

$$
\operatorname{Var}\mathrm{RT} = \operatorname{Var} T + \operatorname{Var} U .
$$

If the decision time has standard deviation
$100$ ms, the response time has standard deviation

$$
\sqrt{100^2 + 28.9^2} \approx 104 \text{ ms}.
$$

So the spread of $\mathrm{RT}$ is almost entirely the spread of $T$. Means also
add: $\mathbb{E}\,\mathrm{RT} = \mathbb{E}\,T + T_{er}$.

## Depends on

- [Two-boundary Wiener diffusion](wiener-diffusion-decision-process.md)

## Proof depends on

None.

## Sources

- R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for
  two-choice decision tasks", *Neural Computation* 20(4) (2008) 873–922,
  Section 2 and Figure 1 (bottom panel: encoding time $u$, decision time $d$,
  response output time $w$; the nondecision component $u + w$ has mean $T_{er}$
  and is uniform with range $s_t$; the worked example with $s_t = 100$ ms,
  SD $28.9$ ms, decision SD $100$ ms and combined SD $104$ ms). Open author
  manuscript: PubMed Central [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/).
- D. van Ravenzwaaij, C. Donkin and J. Vandekerckhove, "The EZ diffusion model
  provides a powerful test of simple empirical effects", *Psychonomic Bulletin &
  Review* 24(2) (2017) 547–556, section "The diffusion model":
  $\mathrm{RT} = \mathrm{DT} + T_{er}$, with $T_{er}$ shifting the decision-time
  distribution. Open access: PubMed Central PMC5389995.
- R. Ratcliff and F. Tuerlinckx, "Estimating parameters of the diffusion model:
  Approaches to dealing with contaminant reaction times and parameter
  variability", *Psychonomic Bulletin & Review* 9(3) (2002) 438–481, section
  "The Diffusion Model" (the uniform $T_{er}$ distribution is convolved with the
  decision-time distribution) and Appendix A (the lowest observable response
  time is $T_{er}$). Open copy: PubMed Central PMC2474747.
- D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage
  times in Wiener diffusion models", *Journal of Mathematical Psychology* 53(4)
  (2009) 222–230, Section 1 (the response time is $t_d + t_{er}$).
