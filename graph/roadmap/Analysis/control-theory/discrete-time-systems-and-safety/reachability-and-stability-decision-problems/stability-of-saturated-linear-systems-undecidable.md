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

## Expansion

- Define a $\sigma_0^*$-function as a composition of finitely many maps $x\mapsto\sigma(Ax)$, with $\sigma$ the componentwise saturation function and $A$ a rational matrix (Section 6, p. 455).
- Prove that it is undecidable whether a given $\sigma_0^*$-function $\mathbb R^4\to\mathbb R^4$ is [globally asymptotically stable](global-asymptotic-stability-of-discrete-time-maps.md) (Lemma 6.4(ii), p. 457).
- Prove that for every $\sigma_0^*$-function $f=f_k\circ\cdots\circ f_1:\mathbb R^4\to\mathbb R^4$ with $f_j(x)=\sigma(A_jx)$, $A_j\in\mathbb Q^{d_j\times d_{j-1}}$ and $d_0=d_k=4$, the saturated linear system $x\mapsto\sigma(Ax)$ on $\mathbb R^{d_0+\cdots+d_k}$, with $A$ the block matrix carrying $A_k$ in its top-right block and $A_1,\ldots,A_{k-1}$ below the diagonal, is globally asymptotically stable if and only if $f$ is (proof of Theorem 2.1, p. 458).

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; read in the authors' copy at <http://web.mit.edu/people/jnt/Papers/J085-01-vb-satur.pdf>: Theorem 2.1 (main statement, for saturated linear functions $x \mapsto \mathrm{sat}(Ax)$ with $A \in \mathbb Q^{n \times n}$) and its proof in Sections 3 to 6, which uses Hooper's undecidability of Turing machine immortality (Theorem 3.2 there).
- Milan Korda, "Stability and performance verification of dynamical systems controlled by neural networks: algorithms and complexity", *IEEE Control Systems Letters* 6, 2022, pp. 3265–3270, <https://doi.org/10.1109/LCSYS.2022.3181806>; read as arXiv:2102.02273v5, <https://arxiv.org/abs/2102.02273v5>: the statement as recalled (as Theorem 2.1 of the first source) in the proof of Theorem 3 of that version, with the saturation function and rational matrix as above.
