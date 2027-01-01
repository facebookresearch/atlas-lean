# Five distinct roots are necessary for a Casas–Alvero counterexample

Let $f\in\mathbb C[X]$ have degree $d>0$. Assume there is no degree-one polynomial $L\in\mathbb C[X]$ with $f=L^d$. Write $f^{(j)}$ for the result of differentiating $f$ formally $j$ times.

**Theorem (Castryck–Laterveer–Ounaïes).** If for every $j\in\{1,\ldots,d-1\}$ there is a complex number $a_j$ with

$$
f(a_j)=f^{(j)}(a_j)=0,
$$

then $f$ has at least five **distinct** complex roots. The choice of $a_j$ may depend on $j$, and a root counts only once in the conclusion regardless of its multiplicity.

In the authors’ Definition 1, the shared-root condition uses the order-$j$ Hasse derivative. Over $\mathbb C$ this is $f^{(j)}/j!$, so it has the same zeros as $f^{(j)}$. The theorem restricts a hypothetical counterexample; it does not assert that one exists.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md), here over $\mathbb C$, supplies the polynomial $f$ and the degree-one polynomials whose powers are excluded.
- [Hasse differentiation of order $k$](../definition.md) defines the operator in Definition 1; [Comparing repeated ordinary differentiation with a Hasse derivative](../iterated-ordinary-derivative.md) gives the factorial relation used above.

## Proof depends on

- Proposition 12 gives at least two distinct roots in the relative interior of the convex hull of the roots, so if there were just four roots they would be collinear.
- The Gauss–Lucas theorem (every root of the derivative of a nonconstant complex polynomial lies in the convex hull of its roots) has no page yet. The source uses it in the proof of Proposition 12, to obtain $f^{(m)}(0)=\dots=f^{(d-1)}(0)=0$ in its normalization, and in the last two cases of Theorem 13, for the bounds $a<-\sqrt5\,b$ and $a<-\sqrt3\,b$ (in the source's notation), which feed the inequalities from Lemma 11.
- Lemma 6 permits an invertible affine change of variable and a nonzero scalar multiple of the polynomial, so the four roots can be placed on the real line for the proof.
- Proposition 10 bounds the largest root multiplicity $m$ by $d-3$, while the shared root of $f$ and $f'$ has multiplicity at least two.
- For $m\le d-5$, the proof uses [Rolle's theorem](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md) to obtain simple zeros of the high derivatives, in conflict with the repeated root forced by their prescribed zeros.
- In the cases $m=d-4$ and $m=d-3$, Lemma 11 applies [Newton's recurrence for the power sums of a polynomial](../../../deep-power-sum-congruences/poly-power-sum-succ.md) to the derivatives of $f$, relating the root power sums to the coefficients, and the resulting inequalities contradict the known cases through degree seven as recalled from Díaz-Toca and González-Vega.

## Expansion

Formalize the separate shared-root witnesses and the number of distinct roots, then exclude four-root configurations using the normalized real polynomial and its root multiplicities.

## Related results

- [Linear powers detected by Hasse derivatives in prime-power and twice-prime-power degrees](https://github.com/facebookresearch/atlas-lean/blob/fdba95bd9762306ad7298720a4f9aa892352d2cb/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/common-factors-with-hasse-derivatives/linear-powers-in-prime-power-degrees.md) rules out counterexamples in particular degree families; the present bound on distinct roots imposes no such restriction on the degree.

## Sources

- Wouter Castryck, Robert Laterveer and Myriam Ounaïes, *Constraints on counterexamples to the Casas–Alvero conjecture, and a verification in degree 12*, *Mathematics of Computation* **83** (2014), no. 290, 3017–3037. DOI: `10.1090/S0025-5718-2014-02809-3`; Zbl 1328.12001. Locators for [arXiv:1208.5404v1](https://arxiv.org/pdf/1208.5404v1): Definition 1 on p. 4, Lemma 6 on p. 6, Proposition 10 on pp. 7–8, Lemma 11 and Proposition 12 on p. 8, and Theorem 13 with its proof on pp. 9–10.
