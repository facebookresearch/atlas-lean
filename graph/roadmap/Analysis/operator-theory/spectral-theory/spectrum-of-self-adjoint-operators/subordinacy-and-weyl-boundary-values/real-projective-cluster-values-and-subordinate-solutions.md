# Real projective cluster values and subordinate solutions

At real energy $\lambda$ there exists a nonzero sequentially subordinate solution at $b$ if and only if there is a sequence $\varepsilon_j\downarrow0$ for which $m_\alpha(\lambda+i\varepsilon_j)$ has a limit in $\mathbb R\cup\{\infty\}$. Infinity here is a single projective point: convergence to it means that the modulus tends to infinity. For a corresponding subordinate solution $u$ the value is given by its left-hand data:

$$\frac{\cos\alpha\,(pu')(a)+\sin\alpha\,u(a)}{\cos\alpha\,u(a)-\sin\alpha\,(pu')(a)}.$$

A zero denominator means the projective point at infinity. This is a subsequence statement, not a claim that the full boundary limit exists at every energy.

## Depends on

- [Endpoint normalization of the Weyl solution](endpoint-normalization-of-the-weyl-solution.md)
- [Truncated norms and sequential subordinacy](truncated-norms-and-sequential-subordinacy.md)
- [The projective line is the one-point compactification](../../../../../Geometry/affine-and-projective-geometry/projective-line/one-point-compactification/homeomorph-projectivization.md): for real directions the real boundary together with the single point at infinity is the real projective line.

## Proof depends on

- [Two-sided estimate at the matching norm scale](two-sided-estimate-at-the-matching-norm-scale.md): for the real direction represented by $s_\beta$, match the heights using the norms of $s_\beta,c_\beta$. Along these heights, a norm ratio tending to zero is equivalent to $|m_\beta|$ tending to infinity; the angle change then gives the corresponding cluster value of $m_\alpha$.
- [Boundary-angle representatives of real solution lines](boundary-angle-representatives-of-real-solution-lines.md): choose $\beta$ so that the real solution line under consideration is represented by $s_\beta$, whose endpoint quotient in the $\beta$ coordinate is infinity.
- [Weyl coefficients under a change of boundary angle](weyl-coefficients-under-a-change-of-boundary-angle.md): transport the infinite limit from the matching-scale estimate to the fixed $\alpha$ coordinate. Conversely, a real projective cluster value in the $\alpha$ coordinate specifies a real solution line by the endpoint quotient; in the angle representing that line, the inverse change gives an infinite limit along the same sequence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=255), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.5, Lemma 9.24 and (9.93), p. 243; §9.3, boundary quotient (9.52), p. 235; §9.5, sequential convention (9.92), p. 243. The angle-change identity (9.72) is posed as an exercise in Problem 9.10, p. 238, and used explicitly in the proof of Lemma 9.24, p. 243; the displayed endpoint value here is (9.93).
