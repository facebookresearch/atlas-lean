# Two-node divided difference as a segment integral

**Lemma (cf. Pemantle, Wilson and Melczer, §10.5, Exercise 10.14).** Let $v_1,v_2\in\mathbb C$ be distinct, and let $f$ be holomorphic on an open neighbourhood of the segment joining them. Then

$$\frac{f(v_1)-f(v_2)}{v_1-v_2}=\int_0^1 f'\bigl(tv_1+(1-t)v_2\bigr)\,dt.$$

Here $dt$ is Lebesgue measure on the real parameter interval $[0,1]$, not arclength on the complex segment.

For $n\ge 2$ distinct complex nodes $v_1,\ldots,v_n$, the convention here is $\sum_{j=1}^n f(v_j)/\prod_{r\ne j}(v_j-v_r)$, with the product over the other nodes. Reversing each factor to $v_r-v_j$, as in the residue computation in the proof of Lemma 10.58 on printed p. 347, multiplies the sum by $(-1)^{n-1}$, which is $-1$ for two nodes.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.5, projected simplex convention and Lemma 10.58, equation (10.29), printed p. 346; residue computation in the proof of Lemma 10.58 and Exercise 10.14, printed p. 347. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=346).
