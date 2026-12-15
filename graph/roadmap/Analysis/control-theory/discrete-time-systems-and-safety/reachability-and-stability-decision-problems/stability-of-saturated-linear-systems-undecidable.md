# Global asymptotic stability of saturated linear systems is undecidable

No algorithm decides, given a rational square matrix A, whether the saturated linear system x⁺ = sat(Ax), with saturation applied componentwise, is globally asymptotically stable.

**Theorem (Blondel, Bournez, Koiran and Tsitsiklis).** For $v \in \mathbb R^n$ let $\mathrm{sat}(v)$ be the componentwise saturation $\mathrm{sat}(v)_i = \min(\max(v_i, -1), 1)$. The following problem is undecidable: given $n \ge 1$ and a matrix $A \in \mathbb Q^{n \times n}$, is the saturated linear system

$$
x_{k+1} = \mathrm{sat}(A x_k), \qquad x_k \in \mathbb R^n,
$$

[globally asymptotically stable](global-asymptotic-stability-of-discrete-time-maps.md)?

The dimension $n$ is part of the input. The map $x \mapsto \mathrm{sat}(Ax)$ is continuous, piecewise affine and fixes the origin.

## Depends on

- [Global asymptotic stability of a discrete-time system](global-asymptotic-stability-of-discrete-time-maps.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Strong simulation of Turing machines by sigma-star functions in dimension two](strong-simulation-of-turing-machines-by-sigma-star-functions.md)
- [The hyperplane trajectory problem for sigma-star functions is undecidable](hyperplane-trajectories-of-sigma-star-functions-undecidable.md)
- Turing machine immortality, Theorem 3.2 (Section 3, p. 449), citing Hooper 1966, pp. 219–234.
- Lemmas 6.1–6.3 (Section 6), Lemma 6.4 (pp. 457–458), and the deduction of Theorem 2.1 (pp. 458–459).

## Expansion

- Define the Turing machine quintuple model, its configuration space and partial successor function, and mortal and immortal configurations by whether successive configurations eventually reach a terminal configuration (Section 3, pp. 448–449).
- Prove Hooper's theorem that determining whether a Turing machine has an immortal configuration is undecidable (Theorem 3.2, Section 3, p. 449, citing P. K. Hooper, "The undecidability of the Turing machine immortality problem", *Journal of Symbolic Logic* 31, 1966, pp. 219–234).
- Define the saturation function $\sigma$ and its componentwise extension, a saturated linear function $x\mapsto\sigma(Ax)$ with a rational matrix $A$, and a $\sigma_0^*$-function as a composition of finitely many saturated linear functions (Section 2, pp. 444–445; Section 6, p. 455).
- Define global convergence, mortality and nilpotence for a function $f:X\to X$ fixing $0$: respectively, every trajectory converges to $0$; every initial point reaches $0$ at some integer time $t\geq 0$; and some iterate $f^k$, with $k\geq 1$, is identically $0$ (Section 2, p. 444).
- Prove Lemma 6.4 by reducing Theorem 5.1 to deciding each of global convergence, [global asymptotic stability](global-asymptotic-stability-of-discrete-time-maps.md), mortality and nilpotence for $\sigma_0^*$-functions $\mathbb R^4\to\mathbb R^4$, using Lemmas 6.1–6.3 (Section 6, pp. 457–458).
- Prove Theorem 2.1 for all four properties of saturated linear functions by the deduction from Lemma 6.4 (Section 6, pp. 458–459).

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; read in the authors' copy at <http://web.mit.edu/people/jnt/Papers/J085-01-vb-satur.pdf>: Theorem 2.1 (main statement, for saturated linear functions $x \mapsto \mathrm{sat}(Ax)$ with $A \in \mathbb Q^{n \times n}$) and its proof in Sections 3 to 6, which uses Hooper's undecidability of Turing machine immortality (Theorem 3.2 there).
- Milan Korda, "Stability and performance verification of dynamical systems controlled by neural networks: algorithms and complexity", *IEEE Control Systems Letters* 6, 2022, pp. 3265–3270, <https://doi.org/10.1109/LCSYS.2022.3181806>; read as arXiv:2102.02273v5, <https://arxiv.org/abs/2102.02273v5>: the statement as recalled (as Theorem 2.1 of the first source) in the proof of Theorem 3 of that version, with the saturation function and rational matrix as above.
