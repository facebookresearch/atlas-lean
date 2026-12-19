# Complex multiplication scales real inner products

**Lemma (Romik, §3.1, printed p. 6, calculation following Definition 1).** Let $a,u,v\in\mathbb C$ with $a\ne 0$. View complex numbers as vectors in the real Euclidean plane, and write $\langle u,v\rangle_{\mathbb R}$ for their ordinary dot product. Applying the same multiplier $a$ to both vectors gives

$$
\langle au,av\rangle_{\mathbb R}=|a|^2\langle u,v\rangle_{\mathbb R},
$$

where $|a|$ is the modulus of $a$.

**Proof.** The dot product is $\langle u,v\rangle_{\mathbb R}=\operatorname{Re}(u\overline v)$, where the bar denotes complex conjugation. Using $a\overline a=|a|^2$, which is real, gives

$$
\operatorname{Re}\bigl((au)\overline{av}\bigr)
=\operatorname{Re}\bigl(|a|^2u\overline v\bigr)
=|a|^2\langle u,v\rangle_{\mathbb R}.
$$

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=9), MAT 205A, revision of May 14, 2020, §3.1, displayed tangent inner-product calculation following Definition 1, printed p. 6.
