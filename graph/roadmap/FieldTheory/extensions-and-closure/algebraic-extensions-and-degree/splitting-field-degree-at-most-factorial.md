# A polynomial of degree $n$ has a splitting field of degree at most $n!$

Let $F$ be a field and let $f \in F[X]$ be a nonzero polynomial of degree $n$. A field $E$ containing $F$ *splits* $f$
if $f = a \prod_{i=1}^{n} (X - \alpha_i)$ in $E[X]$ for some $a \in F$ and $\alpha_1, \dots, \alpha_n \in E$, and a
*splitting field* of $f$ is a field containing $F$ that splits $f$ and is [generated](../generated-subfield.md) over $F$ by the roots of $f$. Then
$f$ has a splitting field $E_f$ with

$$
[E_f : F] \le n!,
$$

where $[E_f : F]$ is the [degree of the extension](degree-of-a-field-extension.md). The bound also holds for $f = 0$, taking its degree to be $0$ and its splitting field to be $F$ itself.

## Sources

- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 2, section "Splitting fields", definition of splitting and of a splitting field, p. 28, and Proposition 2.7, p. 29.
