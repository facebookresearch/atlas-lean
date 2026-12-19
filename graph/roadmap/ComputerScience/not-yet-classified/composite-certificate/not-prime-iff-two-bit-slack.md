# Two-bit slack for a compositeness witness

For an integer $x\ge2$, nonprimality is
equivalent to the existence of natural factors $a,b$ strictly between one and $x$ whose product
is $x$ and whose two binary numerals have total length at most $s(x)+2$. Here $s(x)$ is the
number of bits in $x$ with no leading zeroes, and the two factors are separate fields.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. For a composite input the source allows two extra bits for the sum of the separate binary widths of its two proper factors. The two-bit criterion is formalized here for $x\ge2$, with two separate fields and no encoding overhead.
