# Two-boundary Wiener diffusion decision process

**Definition.** Fix a drift rate $v \in \mathbb{R}$, a boundary separation
$a > 0$, a starting point $z \in [0, a]$ and a diffusion coefficient $s > 0$.
Let $W$ be a standard Brownian motion ($W_0 = 0$, $\operatorname{Var} W_t = t$).
The *evidence process* is

$$
X_t = z + v t + s W_t, \qquad t \ge 0,
$$

the *decision time* is the first exit time from the open interval $(0, a)$,

$$
T = \inf\{\, t \ge 0 : X_t \notin (0, a) \,\},
$$

and on the event $\{T < \infty\}$ the *choice* is $C = \text{upper}$ if
$X_T = a$ and $C = \text{lower}$ if $X_T = 0$. The two-boundary Wiener
diffusion decision process with parameters $(v, a, z, s)$ is the random pair
$(C, T)$.

Equivalently, $X$ solves $dX_t = v\,dt + s\,dW_t$ with $X_0 = z$, and both
boundaries are absorbing: the process is stopped at $T$.

**Noise convention.** Before imposing the stopping rule, an increment $X_{t+h} - X_t$ of the free evidence process is normal with mean $vh$ and
variance $s^2 h$; $s$ is the within-trial noise standard deviation per square root of unit time.

**Edge cases.**

- If $z = 0$ or $z = a$, then $T = 0$ and $C$ is the boundary at which the process
  starts.
- $v = 0$ is allowed (pure Brownian motion between the boundaries).
- Only $s > 0$ is allowed.
- The drift $v$ is constant within a trial. Models in which the drift changes
  within a trial, for instance with the direction of gaze, are outside this
  definition.

A path that touches a boundary counts as a decision even if it immediately returns to the
interior. On continuous path space, survival past time $t$ means the entire compact interval
$[0,t]$ maps into $(0,a)$, so the exit time is Borel measurable there. On the supplied
Brownian probability space the returned pair is almost-everywhere measurable, and its time
coordinate equals the raw first-exit infimum on every outcome, even off the full-measure
set of continuous paths. An infinite exit time has no choice. Stopping changes the later
evidence, not the free increments.

## Remarks

The source's claims beyond the statement above. Ratcliff and Tuerlinckx (2002), “The Diffusion Model”: “We fixed *s* at 0.1”. Ratcliff and McKoon (2008), §2, on the scale *s*: “if it were doubled, other parameters could be multiplied or divided by two to produce exactly the same fits of the model to data”.

## Sources

- R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for
  two-choice decision tasks", *Neural Computation* 20(4) (2008) 873–922,
  Section 2 ("The Diffusion Model") and Figure 1: starting point $z$, boundaries
  $a$ and $0$, drift rate $v$, within-trial variability $s$ as a scaling
  parameter. Open author manuscript: PubMed Central [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/).
- R. P. P. P. Grasman, E.-J. Wagenmakers and H. L. J. van der Maas, "On the mean
  and variance of response times under the diffusion model with an application
  to parameter estimation", *Journal of Mathematical Psychology* 53(2) (2009)
  55–68, Section 2, Eq. (1) ($dX(t) = \nu\,dt + s\,dW(t)$ on $(0, a)$ from $z$)
  and Section 3.1 (absorbing boundaries; a process started at a boundary
  terminates at once).
- D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage
  times in Wiener diffusion models", *Journal of Mathematical Psychology* 53(4)
  (2009) 222–230, Section 1 (first passage of $X$ out of $(0, a)$ defines the
  choice and the decision time) and footnote 1 (the conventions $\sigma = 0.1$
  and $\sigma = 1$).
- R. Ratcliff and F. Tuerlinckx, "Estimating parameters of the diffusion model:
  Approaches to dealing with contaminant reaction times and parameter
  variability", *Psychonomic Bulletin & Review* 9(3) (2002) 438–481, section
  "The Diffusion Model" ($s$ fixed at $0.1$). Open copy: PubMed Central
  PMC2474747.
