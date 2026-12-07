# Scaling invariance of the diffusion model

**Theorem.** Let $(C, \mathrm{RT})$ be the observation of the diffusion model
with parameters $(v, a, z, s)$ and nondecision time $U$, and let $c > 0$. Then
the observation with parameters $(cv, ca, cz, cs)$ and the same law of $U$ has
the same joint law of $(C, \mathrm{RT})$. Consequently:

1. the joint law of $(C, \mathrm{RT})$ depends on $(v, a, z, s)$ only through
    the ratios $(v/s,\ a/s,\ z/s)$ and on the law of $U$;
2. no data on $(C, \mathrm{RT})$ can determine all four of $v, a, z, s$: two
    parameter vectors that differ by a common positive factor give identical
    predictions, so one scale must be fixed before the others can be estimated.

Choice probabilities, mean response times and every other functional of the
law of $(C, \mathrm{RT})$ are therefore unchanged by the rescaling.

**Convention change.** Taking $c = 10$ maps a parameter vector reported under
$s = 0.1$ to the vector with the same predictions under $s = 1$: drift,
boundary separation and starting point are all multiplied by $10$, and $U$ is
unchanged.

**Scope.** The invariance uses one common factor for $v$, $a$, $z$ and $s$. With condition-specific parameters the number of unconstrained scales depends on which parameters are shared. The invariance alone does not imply a common noise amplitude across conditions.

## Proof

Let $X_t = z + vt + sW_t$ be the evidence process for $(v, a, z, s)$, and build
the process for $(cv, ca, cz, cs)$ from the same Brownian motion:
$X'_t = cz + cvt + csW_t = c X_t$. Because $c > 0$, $X'_t \in (0, ca)$ if and
only if $X_t \in (0, a)$, so the exit times coincide, $T' = T$, and $X'_{T} = ca$
if and only if $X_T = a$, so $C' = C$. Using the same $U$ for both gives
$\mathrm{RT}' = T' + U = \mathrm{RT}$. The two observations are equal pathwise,
hence equal in law.

For item 1 take $c = 1/s$: the parameters $(v/s, a/s, z/s, 1)$ give the same law.
For item 2, $(v, a, z, s)$ and $(cv, ca, cz, cs)$ with $c \ne 1$ are distinct
parameter vectors with the same law of the data.

## Worked example

Under $s = 0.1$, take $v = 0.2$, $a = 0.12$, $z = 0.06$. Under $s = 1$, the
vector $v = 2$, $a = 1.2$, $z = 0.6$ has the same predictions. The [choice-probability and mean-time formulas](diffusion-choice-probability-and-mean-time.md) give the same numbers: both parameterizations have
$va/s^2 = 2.4$, so in both cases the probability of the upper response is
$1/(1 + e^{-2.4}) \approx 0.917$ and the mean decision time is
$(a/2v)\tanh(1.2) \approx 0.250$ s; here $a/(2v) = 0.3$ s in both conventions.

## Depends on

- [Response and nondecision time](diffusion-model-response-time.md)

## Proof depends on

- [Two-boundary Wiener diffusion](wiener-diffusion-decision-process.md)
- [Response and nondecision time](diffusion-model-response-time.md)

## Sources

- R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for
  two-choice decision tasks", *Neural Computation* 20(4) (2008) 873–922,
  Section 2: within-trial variability $s$ is a scaling parameter; if it were
  doubled, the other parameters could be rescaled to give exactly the same fits.
  Open author manuscript: PubMed Central [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/).
- R. Ratcliff and F. Tuerlinckx, "Estimating parameters of the diffusion model:
  Approaches to dealing with contaminant reaction times and parameter
  variability", *Psychonomic Bulletin & Review* 9(3) (2002) 438–481, section
  "The Diffusion Model" ($s$ is a scaling parameter, held fixed at $0.1$; another
  parameter could be fixed instead) and Appendix B (doubling $s$ and doubling the
  other parameters gives the same predicted values). Open copy: PubMed Central
  PMC2474747.
- R. Bogacz, E. Brown, J. Moehlis, P. Holmes and J. D. Cohen, "The physics of
  optimal decision making: A formal analysis of models of performance in
  two-alternative forced-choice tasks", *Psychological Review* 113(4) (2006)
  700–765, p. 704, text after Eq. (9): error rate and mean decision time are
  unchanged when drift, threshold and noise are scaled by the same constant.
- D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage
  times in Wiener diffusion models", *Journal of Mathematical Psychology* 53(4)
  (2009) 222–230, footnote 1: estimates of $v$, $a$ and $z$ under $\sigma = 1$
  are 10 times those under $\sigma = 0.1$.
- C. Donkin, S. D. Brown and A. Heathcote, "The overconstraint of response time
  models: Rethinking the scaling problem", *Psychonomic Bulletin & Review* 16(6)
  (2009) 1129–1135, abstract: a subset of the parameters can be multiplied by the
  same amount without changing predictions, so a single parameter must be fixed;
  fixing more than that constrains the models further.
