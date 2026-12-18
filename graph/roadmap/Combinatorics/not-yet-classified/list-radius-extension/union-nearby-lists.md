# Radius extension by nearby received words

For a finite length-$n$ code $C$ over a finite
alphabet with decidable equality, let a decoder return, at every center, exactly the codewords
within $e$ Hamming errors, where Hamming distance counts disagreeing coordinates. For natural
$s$, take the union of its lists over all centers within $s$ errors of $y$. This union is exactly
the list of codewords within $e+s$ errors of $y$, including when either radius is zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.2, p. 151; see also §2.7, Exercise 2.27, p. 50. The exercises concern enlarging a decoding radius. Here for an exact list oracle the union over all centers within s positions gives exactly the radius-(e+s) list, including zero radii, without a cost claim.
