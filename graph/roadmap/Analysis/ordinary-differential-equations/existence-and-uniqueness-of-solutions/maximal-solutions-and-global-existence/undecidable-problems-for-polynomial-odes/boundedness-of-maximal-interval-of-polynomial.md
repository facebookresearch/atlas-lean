# Boundedness of the maximal interval of polynomial ODEs is undecidable

For an initial-value problem dx/dt = p(t, x), x(t₀) = x₀ with polynomial right-hand side and computable data, no algorithm decides whether the maximal interval on which the solution is defined is bounded; this holds even for one fixed polynomial system of degree at most 56.

**Theorem (Graça, Buescu and Campagnolo).** Consider the initial-value problem

$$
\frac{dx}{dt} = p(t, x), \qquad x(t_0) = x_0,
$$

where $p : \mathbb R^{n+1} \to \mathbb R^n$ has polynomial components and $(t_0, x_0) \in \mathbb R \times \mathbb R^n$, with the coefficients of $p$ and $(t_0, x_0)$ computable reals. A computable real is given as input by a program (a Turing machine) that, given $k$, outputs a rational within $2^{-k}$ of it, so an instance is a finite list of such programs together with the degrees and dimension $n$. The following problem is undecidable: given such $p$ and $(t_0, x_0)$, decide whether the maximal interval of definition of the solution is bounded.

Moreover, there is a fixed vector $p : \mathbb R^{n+1} \to \mathbb R^n$ of computable polynomials, each component of degree at most $56$, such that it is undecidable, given computable $(t_0, x_0)$, whether the maximal interval of the corresponding initial-value problem is bounded.

## Depends on


- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Extensions and maximal solutions of an ordinary differential equation](../extensions-and-maximal-solutions.md)

## Proof depends on


- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [A reciprocal coupling forces a finite right endpoint under eventually uniformly positive drift](reciprocal-coupling-right-endpoint.md)

## Expansion

The reduction needs a polynomial IVP that encodes the input to a universal Turing machine in its initial data and has a solution for all forward times. With halting state $m$, a state coordinate $x_q$ must satisfy the robust bounds used in Section 4, equation (5): for each nonnegative integer step $k$ at which the machine has not halted, $x_q(t)\le m-11/16$ for $0\le t\le k$; if the machine has halted by step $k$, then $x_q(t)\ge m-5/16$ for $t\ge k$. These estimates give the two drift conditions in the [forward reciprocal coupling](reciprocal-coupling-right-endpoint.md), which yields an infinite right endpoint for a nonhalting run and a finite right endpoint for a halting run. To conclude that the maximal interval is bounded exactly when the machine halts, the reduction also needs the time-reversed construction that gives a finite left endpoint for the same halting input. The fixed-system refinement requires the polynomial construction and componentwise degree bound of $56$ using the universal machine with four states and six symbols. The linear exception requires global existence for linear systems with continuous coefficients on $\mathbb R$ (Theorem 14), which makes the boundedness question decidable for that subclass.

## Sources

- Daniel S. Graça, Jorge Buescu and Manuel L. Campagnolo, "Boundedness of the domain of definition is undecidable for polynomial ODEs", *Electronic Notes in Theoretical Computer Science* 202, 2008, pp. 49–57 (Proceedings of the Fourth International Conference on Computability and Complexity in Analysis, CCA 2007), <https://doi.org/10.1016/j.entcs.2008.03.007>; read in the authors' copy dated July 2, 2007 at <http://sqig.math.ist.utl.pt/~sqigmath.daemon/pub/GracaDS/07-GBC-bounded.pdf>: Theorem 12 (main statement) with its proof and Theorem 13 (fixed system of degree at most 56) in Section 4 ("The result") of that copy, whose numbering may differ from the journal's.
