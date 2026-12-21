# Squared-slope trajectories for an ignition front

Fix an [ignition reaction](ignition-reaction.md) $f$ with threshold $\theta_i$ and a trial speed $c\ge 0$.
In the phase plane the independent variable $u$ is temperature. The variable $y$ represents the square
of the profile derivative at that temperature. Write $s^+=\max\{s,0\}$ for a real number $s$.

A *trajectory from the burned state* on $[a,1]$, where $a=\theta_i$ or $a=0$, is a real function
$y\in C([a,1])\cap C^1((a,1))$ satisfying

$$
y'(u)=2\bigl(c\sqrt{y(u)^+}-f(u)\bigr)\quad(a<u<1),\qquad y(1)=0.
$$

On $[\theta_i,1]$ this is the *terminal problem*: no value at $\theta_i$ is prescribed.
A *positive connection* is a trajectory on $[0,1]$ with $y(0)=0$ and $y(u)>0$ for every $0<u<1$.

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

None.

## Sources

- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §2, pp. 2–3, the change of variable before (2.1), problems (2.1) and (2.4) and the restriction to the reacting interval before (2.8), with $p=2$, $d=1$ and $h=0$. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.
