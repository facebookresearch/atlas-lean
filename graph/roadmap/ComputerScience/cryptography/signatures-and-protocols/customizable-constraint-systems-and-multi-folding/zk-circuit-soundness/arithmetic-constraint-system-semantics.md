# Relational semantics of an arithmetic constraint system

An arithmetic constraint system over a commutative ring $R$ consists of polynomial constraints over input, output, and private witness variables whose common zero locus defines the satisfying instance-witness relation.

Let $R$ be a commutative ring with identity (in zero-knowledge proof systems, typically a prime field $\mathbb{F}_p$). An *arithmetic constraint system* over $R$ is a tuple $\mathcal{C} = (n_{\mathrm{in}}, n_{\mathrm{out}}, n_{\mathrm{aux}}, \mathcal{F})$ where $n_{\mathrm{in}}, n_{\mathrm{out}}, n_{\mathrm{aux}} \in \mathbb{N}$ partition the wire indices into public/private inputs $x \in R^{n_{\mathrm{in}}}$, designated outputs $y \in R^{n_{\mathrm{out}}}$, and auxiliary witness wires $w \in R^{n_{\mathrm{aux}}}$, and $\mathcal{F} = (f_1, \dots, f_m)$ is a finite list of polynomials in $R[X_1, \dots, X_{n_{\mathrm{in}}}, Y_1, \dots, Y_{n_{\mathrm{out}}}, W_1, \dots, W_{n_{\mathrm{aux}}}]$.

The *constraint-satisfaction relation* of $\mathcal{C}$ is

$$
\mathcal{R}_{\mathcal{C}} = \bigl\{ (x, y, w) \in R^{n_{\mathrm{in}}} \times R^{n_{\mathrm{out}}} \times R^{n_{\mathrm{aux}}} : f_k(x, y, w) = 0 \text{ for all } 1 \le k \le m \bigr\},
$$

and the induced *input-output relation* (projected onto inputs and outputs) is

$$
\mathrm{IO}(\mathcal{C}) = \bigl\{ (x, y) \in R^{n_{\mathrm{in}}} \times R^{n_{\mathrm{out}}} : \exists w \in R^{n_{\mathrm{aux}}},\ (x, y, w) \in \mathcal{R}_{\mathcal{C}} \bigr\}.
$$

Rank-1 Constraint Systems (R1CS) are the special case where every $f_k$ has the bilinear-minus-linear form $\langle a_k, z \rangle \langle b_k, z \rangle - \langle c_k, z \rangle$ for $z = (1, x, y, w)$, while Plonkish and CCS systems permit higher-degree gate polynomials and lookup predicates.

## Depends on

- [Rank-1 constraint systems](../../relaxed-r1cs-folding-schemes/rank-one-constraint-system.md)
- [Satisfying pair](../../relaxed-r1cs-folding-schemes/is-satisfying.md)
- [Customizable constraint systems](../customizable-constraint-system.md)
- [Arithmetic circuit](../../../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)

## Proof depends on

None.

## Sources

- S. Pailoor, Y. Chen, F. Wang, C. Rodríguez, J. Van Geffen, J. Morton, M. Chu, B. Gu, Y. Feng, and I. Dillig, "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 3 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and Security 4(2–4), Now Publishers, 2022, Chapter 6 ([DOI 10.1561/3300000030](https://doi.org/10.1561/3300000030)).
