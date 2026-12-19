# Vanishing at a pole of the dense-pole potential

**Lemma (Teschl, §6.5, opening example, p. 174).** Let $(r_k)_{k\ge 1}$ enumerate the rationals in $(0,1)$, and let $q$ be the $L^1(0,1)$ sum of the functions $2^{-k}|x-r_k|^{-1/2}$. Fix an index $j\ge 1$. If $f:(0,1)\to\mathbb C$ is continuous and $qf\in L^2(0,1)$, then $f(r_j)=0$. The function spaces here use Lebesgue measure.

## Proof

The nonnegative partial sums increase almost everywhere to a representative of $q$, by monotone convergence and uniqueness of the $L^1$ limit. In particular, $q(x)\ge 2^{-j}|x-r_j|^{-1/2}$ almost everywhere. If $f(r_j)\ne 0$, continuity gives $\delta>0$ and $0<\varepsilon<1-r_j$ such that $|f(x)|\ge\delta$ on $(r_j,r_j+\varepsilon)$. Thus, almost everywhere on that interval,

$$|q(x)f(x)|^2\ge\delta^2 2^{-2j}(x-r_j)^{-1}.$$

The integral of $(x-r_j)^{-1}$ on $(r_j,r_j+\varepsilon)$ diverges, contradicting $qf\in L^2(0,1)$. This is the square-integrability test in the opening example of §6.5, p. 174, applied on one side of the pole.

## Depends on

- [Potential with inverse-square-root poles at rational points](potential-with-inverse-square-root-poles.md)

## Proof depends on

- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=186), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, opening example, p. 174, the rational-pole series and the estimate from a nonzero value at a pole.
