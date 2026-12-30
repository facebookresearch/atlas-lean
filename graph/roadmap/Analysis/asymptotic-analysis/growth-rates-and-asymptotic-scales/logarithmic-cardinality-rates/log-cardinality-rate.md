# Logarithmic cardinality rate

For a natural-number size sequence $a$, take the real
limsup of $\log_2(a_n)/n$ as $n\to\infty$. Mathlib's total logarithm and division make the
term zero at both $a_n=0$ and $n=0$. No boundedness of the sequence of normalized logarithms
is assumed by the definition; if they have no eventual real upper bound (for example
$a_n=2^{n^2}$), the real `limsup` falls back to $0$ rather than $+\infty$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, an unrefereed preprint (not read; unverified). https://cdn.openai.com/pdf/ten-proofs-oai.pdf
- The only source given for this statement is OpenAI's published material (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*), which we have not read; we have not checked the statement against a source.
