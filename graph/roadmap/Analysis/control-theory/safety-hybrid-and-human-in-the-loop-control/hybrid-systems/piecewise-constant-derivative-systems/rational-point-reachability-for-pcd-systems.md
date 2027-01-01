# Rational point reachability for PCD systems

A piecewise-constant derivative (PCD) system in dimension $d$ assigns a constant velocity vector to each region of a finite polyhedral partition of $\mathbb R^d$. The velocity at a boundary is specified by the region containing the point. In the rational input format, each region is given by finitely many linear inequalities, strict or non-strict, with rational coefficients, and each velocity belongs to $\mathbb Q^d$.

Write $f$ for this velocity field. A trajectory is a continuous path $\xi$ on a time interval starting at zero whose right derivative at each time with a right neighborhood in the interval is the assigned velocity:

$$
\lim_{h\downarrow0}\frac{\xi(t+h)-\xi(t)}{h}=f(\xi(t)).
$$

Determinism means that two trajectories from the same point agree for as long as both are defined. The point reachability input consists of a description of the system and two rational points $x,y\in\mathbb Q^d$. The question is whether some trajectory starts at $x$ and visits $y$ at a time $t\ge0$. A visit requires equality at that time, not merely arbitrarily close approaches.

## Depends on

- [Half Space](../../../../../ComputerScience/program-logics-and-verification/safety-verification/decision-problems-for-invariants-and-programs/invariants-of-loops/half-space.md): use rational normal vectors and thresholds.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): the domain is the time interval with its subspace topology.

## Sources

- Shankara Narayanan Krishna and Ashutosh Trivedi, [*Hybrid Automata for Formal Modeling and Verification of Cyber-Physical Systems*](https://arxiv.org/pdf/1503.04928v1#page=15), *Journal of the Indian Institute of Science* 93(3) (2013), §IV-C, p. 15 of arXiv:1503.04928v1, for the deterministic partition model.
- Eugene Asarin, Oded Maler and Amir Pnueli, [*Reachability analysis of dynamical systems having piecewise-constant derivatives*](https://doi.org/10.1016/0304-3975(94)00228-B), *Theoretical Computer Science* 138(1) (1995), 35–65. References follow [Maler’s copy dated November 10, 1994](https://www-verimag.imag.fr/PEOPLE/Oded.Maler/Papers/pcd.pdf): §2, Definitions 1–2 and the point reachability question, pp. 8–9; Corollary 19, p. 37, for rational endpoints. Definition 2 also permits a partially defined field.
