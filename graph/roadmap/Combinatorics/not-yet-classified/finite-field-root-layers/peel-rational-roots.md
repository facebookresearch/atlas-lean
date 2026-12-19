# Bounded rational-root extraction

For a polynomial over a finite field of size $q$
with decidable equality, fix a natural bound on the number of layers. At each step take the
normalized greatest common divisor with $X^q-X$. Stop at one; otherwise collect the field
roots of this layer and divide the current polynomial by it. Stop also on exhausting the
bound, returning all collected roots with multiplicity.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7, Algorithms D.7.1–D.7.2, p. 540 (outer recursion, using exhaustive field evaluation for the inner routine).
