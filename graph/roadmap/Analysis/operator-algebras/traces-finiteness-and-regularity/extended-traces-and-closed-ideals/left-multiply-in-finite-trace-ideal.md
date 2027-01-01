# Left multiplication preserves the closed finite trace ideal

Use the notation of [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md).

If $y\in I_\tau$ and $x\in A$ then $xy\in I_\tau$.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md).

## Proof depends on

- [Left multiplication preserves the finite square-trace domain](left-multiply-in-finite-trace-domain.md).

## Idea

Pass left multiplication to the norm closure using continuity.

## Sources

- OpenAI, [TraceIdealTransportSupport comparator, mul_mem_finiteIdeal_left](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean#L92-L93).
- OpenAI, [scope and accompanying papers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/301.md).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
