# Symplectic cohomology of a Liouville domain

Symplectic cohomology $SH^*(W)$ is the direct limit of Hamiltonian Floer cohomologies of linear-slope Hamiltonians on the completion $\widehat W$ (equivalently, the Floer cohomology of a quadratic Hamiltonian), forming a unital Batalin–Vilkovisky algebra that generalizes quantum cohomology to exact open symplectic manifolds.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $(\widehat W, \widehat\lambda)$ and $2c_1(W) = 0$, over a field $\mathbb K$ (or $\mathbb Z$).

1. **Definition:** Choose a cofinal sequence of linear admissible Hamiltonians $H_1 \le H_2 \le \cdots$ on $\widehat W$ whose slopes $w_k \to +\infty$ avoid the period spectrum of closed Reeb orbits on $(\partial W, \alpha)$, and small time-dependent perturbations making all $1$-periodic Hamiltonian orbits nondegenerate. Monotone continuation maps $HF^*(W; H_k) \to HF^*(W; H_{k+1})$ (bounded in $\widehat W$ by the integrated maximum principle) define the **symplectic cohomology**

$$
SH^*(W) = \varinjlim_{k \to \infty} HF^*(W; H_k) \cong HF^*(\widehat W; H_{\mathrm{quad}}),
$$

graded cohomologically by $n - \operatorname{CZ}(\gamma)$ (so constant orbits in the interior of $W$ sit in degrees $0, \dots, 2n$).

2. **Pair-of-pants product and canonical unit:** Counting perturbed pseudoholomorphic pairs of pants (three-punctured spheres with two inputs and one output) endows $SH^*(W)$ with an associative, graded-commutative product. Taking a small Morse function on $W$ with small positive slope yields the canonical unital ring homomorphism $c^* : H^*(W; \mathbb K) \to SH^*(W)$, whose image of $1 \in H^0(W; \mathbb K)$ is the multiplicative identity $\mathbf 1 \in SH^0(W)$.

3. **Batalin–Vilkovisky operator:** Counting $1$-parameter families of perturbed Floer cylinders whose asymptotic parametrization rotates by $S^1$ defines the degree-$(-1)$ Batalin–Vilkovisky operator $\Delta : SH^*(W) \to SH^{*-1}(W)$.

## Depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Integrated maximum principle for wrapped Floer curves](maximum-principle-for-wrapped-floer-solutions.md)
- [Morse function](../../../differential-topology/morse-theory/is-morse-function.md)

## Proof depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Integrated maximum principle for wrapped Floer curves](maximum-principle-for-wrapped-floer-solutions.md)
- [Morse function](../../../differential-topology/morse-theory/is-morse-function.md)

## Sources

- C. Viterbo, *Functors and computations in Floer homology with applications, I*, Geom. Funct. Anal. 9 (1999), 985–1033, §1–2, [doi:10.1007/s000390050106](https://doi.org/10.1007/s000390050106).
- P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006, International Press, 2008, 211–254, §3–4, [doi:10.4310/cdm.2006.v2006.n1.a4](https://doi.org/10.4310/cdm.2006.v2006.n1.a4).
- A. F. Ritter, *Topological quantum field theory structure on symplectic cohomology*, J. Topol. 6 (2013), 391–489, §2–6, [doi:10.1112/jtopol/jts038](https://doi.org/10.1112/jtopol/jts038).
