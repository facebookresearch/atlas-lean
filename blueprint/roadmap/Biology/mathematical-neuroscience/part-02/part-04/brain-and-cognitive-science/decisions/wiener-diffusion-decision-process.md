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
Two fixed values of $s$ are in common use: $s = 0.1$ and $s = 1$. Parameter
values reported under one convention must be rescaled before they are compared
with values reported under the other (see
[Scale invariance](diffusion-scaling-invariance.md)).

**Edge cases.**

- If $z = 0$ or $z = a$, then $T = 0$ and $C$ is the boundary at which the process
  starts.
- $v = 0$ is allowed (pure Brownian motion between the boundaries).
- Only $s > 0$ is allowed.
- The drift $v$ is constant within a trial. Models in which the drift changes
  within a trial, for instance with the direction of gaze, are outside this
  definition.

## Worked example

With the convention $s = 0.1$, take $v = 0.2$, $a = 0.12$ and $z = a/2 = 0.06$
(time in seconds). Over $h = 10$ ms the increment of $X$ has mean
$0.2 \times 0.01 = 0.002$ and standard deviation $0.1 \times \sqrt{0.01} = 0.01$,
so a single 10 ms step is dominated by noise, while the deterministic part alone
would take $0.06 / 0.2 = 0.3$ s to cover the distance $a - z$ to the upper
boundary.

## Depends on

- [Standard Brownian motion](../../../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md).

## Proof depends on

None.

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
