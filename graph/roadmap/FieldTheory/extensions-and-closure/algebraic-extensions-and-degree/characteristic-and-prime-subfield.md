# Characteristic and prime subfield of a field

Let $F$ be a field and let $\iota \colon \mathbb{Z} \to F$ be the ring homomorphism $n \mapsto n \cdot 1_F$; its kernel is
$(0)$ or $(p)$ for a prime number $p$. The *characteristic* of $F$ is $0$ when the kernel is $(0)$, that is, when
$\iota$ is injective and $\mathbb{Z}$ may be regarded as a subring of $F$; it is the prime $p$ when the kernel is $(p)$,
that is, when $p \cdot 1_F = 1_F + \dots + 1_F$ ($p$ terms) is $0$ in $F$. The *prime subfield* of $F$ is the smallest
subfield of $F$: a copy of $\mathbb{Q}$ when the characteristic is $0$, and a copy of $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$
when the characteristic is $p$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../Algebra/rings-and-fields/subfield.md)
- [Every field has a smallest subfield, a copy of the rationals or of a prime field](smallest-subfield-of-a-field.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Definition 9.5.1, Tag 09FR, <https://stacks.math.columbia.edu/tag/09FR>.
- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "The characteristic of a field", pp. 8–9, for the terms characteristic zero and characteristic $p$.
