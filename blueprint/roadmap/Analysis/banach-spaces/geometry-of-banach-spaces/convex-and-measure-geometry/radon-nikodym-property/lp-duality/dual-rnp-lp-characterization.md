# Bochner Lp duality characterizes RNP of the dual

Let \(E\) be a real or complex Banach space, \(1\le p<\infty\) and \(1/p+1/q=1\). Its dual \(E^*\) has the Radon–Nikodym property if and only if for every finite positive measure \(\mu\) and every such \(p\), the canonical pairing \(J_p:L^q(\mu;E^*)\to(L^p(\mu;E))^*\) is onto. For the reverse implication it is enough that the map is onto for one such \(p\) on \([0,1]\) with its Borel \(\sigma\)-algebra and Lebesgue measure.

## Proof outline

Global RNP gives the density representation for every finite measure. Conversely, let \(T:L^1[0,1]\to E^*\) be bounded and put \(m(A)=T(\mathbf1_A)\), identifying scalar \(L^1\) classes on the Borel and completed Lebesgue spaces. If \(T\ne0\), the vector measure \(m/\lVert T\rVert\) is norm-dominated by Lebesgue measure and defines an \(L^p\) functional. Surjectivity gives a density in \(L^q\subseteq L^1\). Testing on \(\mathbf1_A x\) identifies all evaluations of the measure, hence the measure itself. Rescaling represents \(T\) first on simple functions and then on \(L^1\); the zero operator is immediate. The Lebesgue-interval criterion gives RNP.

## Depends on

- [The Radon–Nikodym property of a Banach space](../characterizations/radon-nikodym-property.md)
- [Continuous dual of a topological module](../../../../../../Topology/topological-modules/dual-space.md)
- [Hölder pairing for Bochner functions and continuous duals](holder-dual-pairing.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [RNP of the dual represents every Lp functional](dual-rnp-lp-representation.md)
- [A dominated dual-valued measure defines an Lp functional](dominated-dual-measure-functional.md)
- [Dominated measures on the Lebesgue interval test RNP](lebesgue-dominated-rnp-test.md)
- [The canonical Bochner dual map is isometric](canonical-lp-dual-isometry.md)

## Sources

- B. Cengiz, [*The Dual of the Bochner Space $L^p(\mu,E)$ for Arbitrary $\mu$*](https://journals.tubitak.gov.tr/math/vol22/iss3/8/), Turkish J. Math. 22 (1998), 343–348, pp. 343–344, opening finite-measure duality result and its evaluation pairing.
- J. J. Uhl Jr., [*Norm Attaining Operators on $L^1[0,1]$ and the Radon–Nikodým Property*](https://msp.org/pjm/1976/63-1/pjm-v63-n1-p23-s.pdf), Pacific J. Math. 63 (1976), 293–300, Lemma B(ii)–(iii), pp. 293–294, for the Lebesgue-interval operator criterion.
