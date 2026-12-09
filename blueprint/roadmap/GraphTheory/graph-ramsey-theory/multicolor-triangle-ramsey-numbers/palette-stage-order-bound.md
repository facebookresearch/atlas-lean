# Order invariant for a palette stage

This definition follows the openai/ten-proofs development at revision 94bc0feb. For natural numbers $a,s,r,n$, the stage order condition is the inequality

$$
(r!)^{as}\ \le\ n\,s^r\,(e^2a^2)^{sr}\,(r!)^s.
$$

Both sides are real numbers, and the powers have natural exponents. In the recursion $n$ is the number of vertices after $r$ steps, not the number of edge colors. This condition specifies the lower bound required of the order of a stage witness; it does not assert that a witness exists.

## Sources

- [OpenAI, `PaletteGrowthBound`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2009-L2013)
- [The order condition in the stage witness](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2044-L2052)
