# Robin's inequality for every $n > 5040$

The statement that for every natural number $n > 5040$,

$$
\sigma(n) < e^{\gamma} \, n \log \log n,
$$

where $\sigma(n)$ is the sum of the positive divisors of $n$, $\gamma$ is the Euler–Mascheroni
constant, and $\log$ is the natural logarithm.

This is the Riemann hypothesis read through Robin's criterion, which states that the Riemann
hypothesis holds if and only if the inequality holds for every $n > 5040$.

## Remarks

**The source's claims beyond the statement above.** Nazardonyavi and Yakubovich (*J. Integer Seq.* 17 (2014), Article 14.2.8, abstract) write: "Robin's theorem states that the Riemann hypothesis is equivalent to the inequality $\sigma(n) < e^\gamma n \log\log n$ for all $n > 5040$, where $\sigma(n)$ is the sum of divisors of $n$ and $\gamma$ is Euler's constant." In their §1 they credit it to G. Robin (*J. Math. Pures Appl.* 63 (1984), 187–213, Theorem 1), their reference [24].

Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and its extension to general classes of L-functions, is probably the most important open problem in pure mathematics today." In a joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." They write that "the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann Hypothesis."

## Proof depends on

- [Riemann hypothesis](../zeros-of-the-riemann-zeta-function/riemann-hypothesis.md)
- [Robin's criterion for the Riemann hypothesis](robin-criterion-for-riemann-hypothesis.md)

## Sources

- Sadegh Nazardonyavi and Semyon Yakubovich, "Extremely Abundant Numbers and the Riemann Hypothesis", Journal of Integer Sequences 17 (2014), Article 14.2.8, abstract and §1, for Robin's criterion, attributed in §1 to Robin, <https://cs.uwaterloo.ca/journals/JIS/VOL17/Nazar/nazar4.tex>.
- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
