# Unique slowly oscillating periodic solution of Wright's equation for α in [1.9, 6]

For every parameter value $\alpha$ between $1.9$ and $6$, Wright's equation has exactly one slowly oscillating periodic solution up to time translation; the proof is computer-assisted and shows that every such solution is asymptotically stable.

**Theorem (Jaquette–Lessard–Mischaikow, Theorem 1.3).** For every $\alpha \in [1.9, 6.0]$, Wright's equation $y'(t) = -\alpha \, y(t - 1)[1 + y(t)]$ has exactly one [slowly oscillating periodic solution](slowly-oscillating-periodic-solution-of-wright.md) up to time translation.

## Depends on

- [Slowly oscillating periodic solution of Wright's equation](slowly-oscillating-periodic-solution-of-wright.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Combined with Xie's analytic result for $\alpha \ge 5.67$, which the source cites, the theorem gives a unique SOPS for every $\alpha \ge 1.9$. Together with the absence of saddle-node bifurcations on the Hopf branch for $\alpha \in [\pi/2 + 7.3165 \times 10^{-4}, 2.3]$ ([no fold up to α = 2.3](no-fold-on-wright-hopf-branch-up-to-2-3.md)) and for $\alpha \in (\pi/2, \pi/2 + 6.830 \times 10^{-3})$, which the source credits to earlier computer-assisted proofs, the source says the theorem completes the proof that the Hopf branch has no saddle-node bifurcation, reducing Jones' conjecture to the absence of isolas of SOPS for $\alpha \in (\pi/2, 1.9)$ (Conjecture 1.4).

## Expansion

A full expansion follows the proof: (1) Xie's reduction (Theorem 1.5, cited to Xie's work): for $\alpha > \pi/2$, if every SOPS of the equivalent equation $x'(t) = -\alpha (e^{x(t-1)} - 1)$, obtained by $x = \ln(1 + y)$, is asymptotically stable, then the SOPS is unique up to time translation; (2) the space $\mathcal X$ of $C^1$ functions with $x(0) = 0$, $x'(0) > 0$ and $x < 0$ on $(-1, 0)$, the reduction map $\kappa(x) = (q(x), \bar q(x), x(1))$, bounding functions (Definition 1.6) and $I_\alpha$-exhaustive sets (Definition 2.1), with the a priori bounds of Section 3 (Lemmas 3.1–3.4 and 3.7, Propositions 3.6, 3.10 and 3.11, Corollary 3.12); (3) the branch-and-prune algorithm whose output is $I_\alpha$-exhaustive (Algorithm 5.1, Theorem 5.2); (4) Xie's characterization of the nontrivial Floquet multipliers through the linearized delay equation and boundary condition of Theorem 4.1, and Algorithm 4.2 with Theorem 4.3: if the algorithm ends with $\Lambda_{\max}(K) < 1$, every SOPS with $\kappa$-image in $K$ is asymptotically stable, and only when the algorithm never reaches its Step 8 is $\Lambda_{\max}(K)$ also an upper bound on the moduli of all nontrivial multipliers (for $\alpha \in [1.90, 2.20]$ it passes Step 8, so stability is proved without that bound); and (5) Algorithm 5.3, which returns true when $\Lambda_{\max}(K) < 1$ on every region of an exhaustive collection, and Theorem 5.4, which turns a true output into uniqueness on the parameter interval, run on subintervals covering $[1.9, 6.0]$ (Section 6).

## Sources

- J. Jaquette, J.-P. Lessard, and K. Mischaikow, *Stability and uniqueness of slowly oscillating periodic solutions to Wright's equation*, J. Differential Equations 263(11) (2017), 7263–7286; locators as in the [author copy](https://www.math.mcgill.ca/jplessard/papers/wright2.pdf) dated May 4, 2017: Section 1, Definition 1.1, Theorem 1.3, Conjecture 1.4, Theorem 1.5 and Definition 1.6; Section 3, Lemmas 3.1–3.4 and 3.7, Propositions 3.6, 3.10 and 3.11 and Corollary 3.12; Sections 2, 4 and 5, Definition 2.1, Theorems 4.1 and 4.3, Algorithms 4.2, 5.1 and 5.3 and Theorems 5.2 and 5.4; Section 6, proof of Theorem 1.3.
