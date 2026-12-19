# Exact list size with a free coordinate

Over a finite alphabet of $q$ letters with
 decidable equality, fix a length-$n$ code $C$, a center $y$ and a prefix symbol $b$. Write
 $B_j$ for the number of original words within $j$ changes of $y$. At radius $e+1$ around
 $(b,y)$, the free extension has exactly $B_{e+1}+\max\{q-1,0\}B_e$ candidates. This counts
 all possible prefix symbols, not just the prefix of the center.

## Sources

- [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §7.6, Exercise 7.3(1), p. 151)](<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>). The exercise asks for a list bound of $qL$, not a formula for the number of candidates. The exact count for each center at positive integer radius is derived here.
