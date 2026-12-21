# Negation of Goemans' cost-preserving no-bottleneck unsplittable-flow conjecture, as a statement

There are a network with one source, finitely many vertices and arcs, and rational data, namely a
capacity and a nonnegative cost on each arc and positive demands, each at a sink other than the
source and none larger than any capacity, and a splittable flow $x$ that meets the demands within
the capacities, such that no unsplittable flow $y$ has both $y_e \le x_e + d_{\max}$ on every arc
$e$ and $\sum_e c_e y_e \le \sum_e c_e x_e$. Here a splittable flow is nonnegative on every arc and
conserves flow, the source sending out the total demand and each sink taking in the demands at it;
an unsplittable flow routes each demand along a single simple path from the source to its sink, its
value on an arc being the sum of the demands routed through that arc; $c_e$ is the cost of the arc
$e$; and $d_{\max}$ is the largest demand.

Skutella writes (§7): "Goemans (personal communication, January 2000) conjectures that the basic
result of Dinitz, Garg, and Goemans [4] discussed above can be generalized to the problem with
costs." In 2022, Morell and Skutella (§5) called it "a famous, yet still unresolved conjecture of
Goemans (see [16])", their reference [16] being Skutella's paper. The Archive of Formal Proofs entry
states: "This entry verifies the finite counterexample announced by Dmitry Rybin in July 2026."

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- M. Skutella, Approximating the single source unsplittable min-cost flow problem, Math. Program. 91 (2002) 493–514, §7, read in the author's manuscript, Preprint 685 (2000) of the Institut für Mathematik, Technische Universität Berlin, as revised on 25 April 2001, https://depositonce.tu-berlin.de/handle/11303/15957, p. 21; S. Morell and M. Skutella, Single source unsplittable flows with arc-wise lower and upper bounds, Math. Program. 192 (2022) 477–496, §5, p. 491; A. Freitas Ramos, D. Barros Hulak, R. J. G. B. de Queiroz, A Formal Counterexample to the Cost-Preserving Single-Source Unsplittable Flow Conjecture, Archive of Formal Proofs, release of 26 October 2026, https://isa-afp.org/entries/Dinitz_Garg_Goemans_Counterexample.html; D. Rybin, Counterexample to the Dinitz-Garg-Goemans Cost Conjecture, post on X, 22 July 2026, as the entry's bibliography gives it (unrefereed).
