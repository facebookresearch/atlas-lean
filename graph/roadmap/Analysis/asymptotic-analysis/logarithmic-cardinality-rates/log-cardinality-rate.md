# Logarithmic cardinality rate

For a natural-number size sequence $a$, take the real
limsup of $\log_2(a_n)/n$ as $n\to\infty$. Mathlib's total logarithm and division make the
term zero at both $a_n=0$ and $n=0$. No boundedness of the sequence of normalized logarithms
is assumed by the definition; if they have no eventual real upper bound (for example
$a_n=2^{n^2}$), the real `limsup` falls back to $0$ rather than $+\infty$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6, 2026), a preprint, Chapter 2, Section 1 (p. 28), where the rate $R_{\rm sph}(s)$ of spherical codes is this limsup for the largest code sizes $A(n,s)$. https://cdn.openai.com/pdf/ten-proofs-oai.pdf
- Claimed statement: `MetricCodes.Spherical.HigherHierarchy.sphericalCodeRate`, in OpenAI's formal development `openai/ten-proofs` at `94bc0feb`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 239–244, with the spherical code sizes replaced by a general sequence. https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244
