# Right multiplication preserves the closed finite trace ideal

Use the notation of [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md).

If $x\in I_\tau$ and $y\in A$ then $xy\in I_\tau$.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md).

## Proof depends on

- [Adjoints preserve the finite square-trace domain](star-in-finite-trace-domain.md).
- [Left multiplication preserves the closed finite trace ideal](left-multiply-in-finite-trace-ideal.md).

## Idea

Extend adjoint invariance to the closure and use the adjoint of a left product.

## Sources

- OpenAI, [TraceIdealTransportSupport comparator, mul_mem_finiteIdeal_right](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean#L94-L95).
- OpenAI, [scope and accompanying papers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/301.md).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
